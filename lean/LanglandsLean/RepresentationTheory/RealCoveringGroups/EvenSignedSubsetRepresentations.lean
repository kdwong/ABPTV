import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedSubsetRepresentations
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.IndexTwoEigenspaces

/-!
# Middle subset size in the even signed permutation group

Home node: `unitary_shimura.signed_subset_representations`.

When the size of a subset is half the number of coordinates, complementation
is an involution of the subset basis. It commutes with the even signed
permutation group. Both of its eigenspaces are irreducible.
-/

noncomputable section

open scoped Classical

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι]

/-- Complementation identifies coefficient spaces on subsets of complementary
sizes.

Blueprint: unitary_shimura.signed_subset_representations
-/
def subsetComplementLinearEquiv (k l : ℕ) (h : k + l = Fintype.card ι) :
    (Set.powersetCard ι k → ℂ) ≃ₗ[ℂ] (Set.powersetCard ι l → ℂ) :=
  LinearEquiv.funCongrLeft ℂ ℂ (Set.powersetCard.compl h)

/-- The equivalence on complementary subset sizes changes the signed action
by the total sign.

Blueprint: unitary_shimura.signed_subset_representations
-/
theorem subsetComplementLinearEquiv_sign_equivariant (k l : ℕ)
    (h : k + l = Fintype.card ι) (g : SignedPermutation ι) (v : Set.powersetCard ι k → ℂ) :
    subsetComplementLinearEquiv k l h (signedSubsetRepresentation k g v) =
      totalCoordinateSign g • signedSubsetRepresentation l g (subsetComplementLinearEquiv k l h v) := by
  let c : Set.powersetCard ι l ≃ Set.powersetCard ι k := Set.powersetCard.compl h
  let pk := subsetPermutation k g.right
  let pl := subsetPermutation l g.right
  funext I
  change subsetSign g.left I.1ᶜ * v (pk.symm (c I)) =
    subsetSign g.left Finset.univ * (subsetSign g.left I.1 * v (c (pl.symm I)))
  have hp : pk.symm (c I) = c (pl.symm I) := by
    apply Subtype.ext
    ext i
    change i ∈ I.1ᶜ.map g.right.symm.toEmbedding ↔
      i ∈ (I.1.map g.right.symm.toEmbedding)ᶜ
    simp only [Finset.mem_map_equiv, Finset.mem_compl, Equiv.symm_symm]
  rw [hp, subsetSign_compl_eq_total_mul, mul_assoc]

/-- Complementation is a permutation on the subsets of middle size. -/
def middleSubsetComplement (k : ℕ) (h : 2 * k = Fintype.card ι) :
    Equiv.Perm (Set.powersetCard ι k) :=
  Set.powersetCard.compl (by simpa only [two_mul] using h)

/-- The linear involution induced by complementation on coefficient
functions on the subsets of middle size. -/
def middleSubsetComplementOperator (k : ℕ) (h : 2 * k = Fintype.card ι) :
    Module.End ℂ ((Set.powersetCard ι k) → ℂ) where
  toFun v I := v (middleSubsetComplement k h I)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem middleSubsetComplement_involutive (k : ℕ) (h : 2 * k = Fintype.card ι)
    (I : (Set.powersetCard ι k)) :
    middleSubsetComplement k h (middleSubsetComplement k h I) = I :=
  Subtype.ext (compl_compl I.1)

private theorem middleSubsetComplementOperator_involutive (k : ℕ)
    (h : 2 * k = Fintype.card ι) (v : (Set.powersetCard ι k) → ℂ) :
    middleSubsetComplementOperator k h (middleSubsetComplementOperator k h v) = v := by
  funext I
  change v (middleSubsetComplement k h (middleSubsetComplement k h I)) = v I
  rw [middleSubsetComplement_involutive]

/-- Complementation intertwines the signed subset representation with its
twist by the total coordinate sign. -/
theorem middleSubsetComplementOperator_sign_equivariant (k : ℕ)
    (h : 2 * k = Fintype.card ι) (g : SignedPermutation ι)
    (v : (Set.powersetCard ι k) → ℂ) :
    middleSubsetComplementOperator k h (signedSubsetRepresentation k g v) =
      totalCoordinateSign g • signedSubsetRepresentation k g (middleSubsetComplementOperator k h v) :=
  subsetComplementLinearEquiv_sign_equivariant k k (by simpa only [two_mul] using h) g v

/-- An eigenspace of the complement operator as a subrepresentation of the
even signed permutation group.

Blueprint: unitary_shimura.signed_subset_representations
-/
def evenSignedSubsetEigenspace (k : ℕ) (h : 2 * k = Fintype.card ι) (t : ℂ) :
    Subrepresentation ((signedSubsetRepresentation k).comp (evenSignedPermutation (ι := ι)).subtype) :=
  signEquivariantEigenspace (signedSubsetRepresentation k) totalCoordinateSign
    (middleSubsetComplementOperator k h) (middleSubsetComplementOperator_sign_equivariant k h) t

private theorem middleSubsetComplementOperator_eigenspace_ne_bot [Nonempty ι]
    (k : ℕ) (h : 2 * k = Fintype.card ι) (t : ℂ) (ht : t * t = 1) :
    (middleSubsetComplementOperator k h).eigenspace t ≠ ⊥ := by
  have hk : k ≤ Fintype.card ι := by omega
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (by simpa using hk)
  let X := (Set.powersetCard ι k)
  let I : X := ⟨S, hS⟩
  let c := middleSubsetComplement k h
  have hne : c I ≠ I := by
    intro hc
    obtain ⟨i⟩ := ‹Nonempty ι›
    have he : I.1ᶜ = I.1 := congrArg Subtype.val hc
    have hm : ¬ i ∈ I.1 ↔ i ∈ I.1 := by
      rw [← Finset.mem_compl, he]
    tauto
  let v : X → ℂ := fun J ↦ if J = I then 1 else if J = c I then t else 0
  have hci : c (c I) = I := middleSubsetComplement_involutive k h I
  apply ((middleSubsetComplementOperator k h).eigenspace t).ne_bot_iff.mpr
  refine ⟨v, Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · funext J
    change v (c J) = t * v J
    by_cases hJ : J = I
    · subst J
      simp [v, hne]
    by_cases hJ' : J = c I
    · subst J
      simp [v, hci, hne, ht]
    have h₁ : c J ≠ I := by
      intro he
      apply hJ'
      exact (middleSubsetComplement_involutive k h J).symm.trans (congrArg c he)
    have h₂ : c J ≠ c I := fun he ↦ hJ (c.injective he)
    simp [v, hJ, hJ', h₁, h₂]
  · intro hv
    have hI := congrFun hv I
    simp [v] at hI

/-- Each of the two complement eigenspaces at middle subset size is
irreducible for the even signed permutation group.

Blueprint: unitary_shimura.signed_subset_representations
-/
theorem evenSignedSubsetEigenspace_irreducible [Nonempty ι] (k : ℕ)
    (h : 2 * k = Fintype.card ι) (t : ℂ) (ht : t * t = 1) :
    Representation.IsIrreducible (evenSignedSubsetEigenspace k h t).toRepresentation := by
  have hk : k ≤ Fintype.card ι := by omega
  have := signedSubsetRepresentation_irreducible (ι := ι) k hk
  exact signEquivariantEigenspace_irreducible _ _ totalCoordinateSign_one_or_neg _
    (middleSubsetComplementOperator_involutive k h)
    (middleSubsetComplementOperator_sign_equivariant k h) t ht
    (middleSubsetComplementOperator_eigenspace_ne_bot k h t ht)

/-- In middle degree the two complement eigenspaces are disjoint and span
the restriction of the signed subset representation to the even group.

Blueprint: unitary_shimura.signed_subset_representations
-/
theorem evenSignedSubsetEigenspaces_inf_sup (k : ℕ) (h : 2 * k = Fintype.card ι) :
    evenSignedSubsetEigenspace k h 1 ⊓ evenSignedSubsetEigenspace k h (-1) = ⊥ ∧
      evenSignedSubsetEigenspace k h 1 ⊔ evenSignedSubsetEigenspace k h (-1) = ⊤ := by
  let T := middleSubsetComplementOperator k h
  constructor
  · apply Subrepresentation.toSubmodule_injective
    change T.eigenspace 1 ⊓ T.eigenspace (-1) = ⊥
    apply eq_bot_iff.mpr
    intro v hv
    obtain ⟨hv₁, hv₂⟩ := Submodule.mem_inf.mp hv
    have hp := Module.End.mem_eigenspace_iff.mp hv₁
    have hn := Module.End.mem_eigenspace_iff.mp hv₂
    simp only [one_smul, neg_one_smul] at hp hn
    have hz : (2 : ℂ) • v = 0 := by
      simpa only [two_smul] using add_eq_zero_iff_eq_neg.mpr (hp.symm.trans hn)
    simpa using (smul_eq_zero.mp hz).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
  · apply Subrepresentation.toSubmodule_injective
    change T.eigenspace 1 ⊔ T.eigenspace (-1) = ⊤
    apply top_unique
    intro v _
    let vp := (1 / 2 : ℂ) • (v + T v)
    let vm := (1 / 2 : ℂ) • (v - T v)
    apply Submodule.mem_sup.mpr
    refine ⟨vp, Module.End.mem_eigenspace_iff.mpr ?_, vm,
      Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · dsimp only [vp]
      rw [map_smul, map_add, middleSubsetComplementOperator_involutive, one_smul, add_comm]
    · dsimp only [vm]
      rw [map_smul, map_sub, middleSubsetComplementOperator_involutive, neg_one_smul,
        ← smul_neg, neg_sub]
    · dsimp only [vp, vm]
      module

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoRowRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalWeylCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRestrictionClasses

/-! # The two-row parameters of the petite type A Weyl representations -/

noncomputable section

open CategoryTheory Equiv RootPairing Set

namespace Langlands.RealCoveringGroups

variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "S" => Perm J
local notation "r" => ((n + 1) / 2)

private theorem degree_le_of_disjoint_negative_eigenvalues {k l : ℕ}
    (p : Fin k × Bool ↪ J) (v : typeATwoRowFDRep n l) (hv : v ≠ 0)
    (hs : ∀ i : Fin k, (typeATwoRowFDRep n l).ρ
      (swap (p (i, false)) (p (i, true))) v = -v) : k ≤ l := by
  classical
  cases l with
  | zero =>
    by_contra! h
    have e := hs ⟨0, h⟩
    let x : ℂ := v
    have hx : x = -x := e
    have hz : x = 0 := by linear_combination (1 / 2 : ℂ) * hx
    exact hv hz
  | succ l =>
    have hfv : v.val ≠ 0 := fun h ↦ hv (Subtype.ext h)
    obtain ⟨T, hT⟩ : ∃ T : powersetCard J (l + 1), v.val T ≠ 0 := by
      by_contra! h
      exact hfv (funext h)
    have hmove (i : Fin k) :
        powersetCard.map (l + 1) (swap (p (i, false)) (p (i, true))).toEmbedding T ≠ T := by
      intro hf
      have he := congrFun (congrArg Subtype.val (hs i)) T
      change v.val (powersetCard.map (l + 1)
        (swap (p (i, false)) (p (i, true))).symm.toEmbedding T) = -(v.val T) at he
      rw [symm_swap, hf] at he
      exact hT (by linear_combination he / 2)
    have he := card_filter_swap_moves_subset_le p T
    simpa only [Finset.filter_true_of_mem (fun i _ ↦ hmove i), Finset.card_univ, Fintype.card_fin]
      using he

set_option backward.isDefEq.respectTransparency false in
/-- The two-row Specht representations in the permitted range have
distinct isomorphism classes. -/
theorem typeATwoRowFDRep_degree_eq_of_equiv (p : Fin r × Bool ↪ J)
    {k l : ℕ} (hk : k ≤ r) (hl : l ≤ r)
    (e : Representation.Equiv (typeATwoRowFDRep n k).ρ (typeATwoRowFDRep n l).ρ) : k = l := by
  have hle {a b : ℕ} (ha : a ≤ r)
      (f : Representation.Equiv (typeATwoRowFDRep n a).ρ (typeATwoRowFDRep n b).ρ) :
      a ≤ b := by
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      obtain ⟨v, hv, hs⟩ := exists_twoRowDeletionKernel_pair_eigenvector p ha
      let q : Fin (a + 1) × Bool ↪ J :=
        ⟨fun x ↦ p (Fin.castLE ha x.1, x.2), fun x y H ↦
          Prod.ext (Fin.ext (congrArg (fun z : Fin r × Bool ↦ z.1.val) (p.injective H)))
            (congrArg (fun z : Fin r × Bool ↦ z.2) (p.injective H))⟩
      have hfv : f v ≠ 0 := by
        intro H
        apply hv
        apply f.toLinearEquiv.injective
        exact H.trans (map_zero f.toLinearEquiv).symm
      apply degree_le_of_disjoint_negative_eigenvalues q (f v) hfv
      intro i
      let g := swap (q (i, false)) (q (i, true))
      have he := hs (Fin.castLE ha i)
      have hi : (Fin.castLE ha i).val < a + 1 := i.isLt
      have he' : (twoRowDeletionKernel (ι := J) a).toRepresentation g v = -v := by
        exact (he.trans (congrArg (fun t : ℂ ↦ t • v) (if_pos hi))).trans (neg_one_smul ℂ v)
      change (typeATwoRowFDRep n b).ρ g (f v) = -f v
      exact (f.toIntertwiningMap.isIntertwining _ _ g v).symm.trans
        ((congrArg f he').trans (map_neg f.toLinearEquiv v))
  exact le_antisymm (hle hk e) (hle hl e.symm)

section RootPairing

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
  [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N]
  {Q : RootPairing ι ℝ M N} [Q.IsRootSystem] [Q.IsCrystallographic] [Q.IsReduced]

/-- The root system of a nonempty type A chain is irreducible. -/
theorem typeA_rootSystem_isIrreducible (b : Q.Base) (s : b.support ≃ Fin n)
    (hc : ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (s i) (s j))
    (hn : 1 ≤ n) : Q.IsIrreducible := by
  classical
  let α (i : Fin n) := s.symm i
  let v (i : Fin n) := Q.root (α i).val
  letI : Nontrivial M := ⟨v ⟨0, hn⟩, 0, Q.ne_zero _⟩
  apply RootPairing.IsIrreducible.mk' Q
  intro q hq hne
  let q' : Q.invtRootSubmodule := ⟨q, Q.mem_invtRootSubmodule_iff.mpr hq⟩
  have hv {i j : Fin n} (hij : i.val + 1 = j.val ∨ j.val + 1 = i.val)
      (hi : v i ∈ q) : v j ∈ q := by
    by_contra hj
    have hz := LinearMap.mem_ker.mp (RootPairing.invtRootSubmodule.le_ker_coroot' q' hj hi)
    have hz' : b.cartanMatrix (α i) (α j) = 0 := b.cartanMatrix_apply_eq_zero_iff_pairing.mpr hz
    have hnij : i ≠ j := fun H ↦ by subst j; omega
    rw [hc, s.apply_symm_apply, s.apply_symm_apply] at hz'
    simp [CartanMatrix.A, Matrix.of_apply, hnij, hij] at hz'
  have hex : ∃ i, v i ∈ q := by
    by_contra! H
    apply hne
    apply le_antisymm _ bot_le
    intro x hx
    have hz (i : b.support) : Q.coroot' i.val x = 0 := by
      have hp : Q.root i.val ∉ q := by simpa [v, α] using H (s i)
      exact LinearMap.mem_ker.mp (RootPairing.invtRootSubmodule.le_ker_coroot' q' hp hx)
    have he : Q.toPerfPair x = 0 := by
      apply b.toCoweightBasis.ext
      intro i
      simpa using hz i
    have hx₀ : x = 0 := Q.toPerfPair.injective (by simpa using he)
    simp [hx₀]
  obtain ⟨i, hi⟩ := hex
  have up (x y : Fin n) (hxy : x.val ≤ y.val) (hx : v x ∈ q) : v y ∈ q := by
    induction m : y.val - x.val generalizing y with
    | zero =>
      have : y = x := Fin.ext (by omega)
      simpa [this] using hx
    | succ m ih =>
      let z : Fin n := ⟨y.val - 1, by omega⟩
      exact hv (Or.inl (by dsimp [z]; omega))
        (ih z (by dsimp [z]; omega) (by dsimp [z]; omega))
  have down (x y : Fin n) (hxy : y.val ≤ x.val) (hx : v x ∈ q) : v y ∈ q := by
    induction m : x.val - y.val generalizing y with
    | zero =>
      have : y = x := Fin.ext (by omega)
      simpa [this] using hx
    | succ m ih =>
      let z : Fin n := ⟨y.val + 1, by omega⟩
      exact hv (Or.inr rfl) (ih z (by dsimp [z]; omega) (by dsimp [z]; omega))
  apply top_unique
  rw [← b.toWeightBasis.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  rw [b.toWeightBasis_apply]
  rcases le_total i.val (s j).val with h | h
  · simpa [v, α] using up i (s j) h hi
  · simpa [v, α] using down i (s j) h hi

private theorem typeA_adjacent_are_transpositions (b : Q.Base) (s : b.support ≃ Fin n)
    (hc : ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (s i) (s j))
    (u : Equiv.Perm (Fin (n + 1)) ≃* Q.weylGroup)
    (hu : ∀ i : b.support, u (swap (s i).castSucc (s i).succ) = weylGroup.ofIdx Q i.val) :
    ∀ i ∈ b.support, ∀ j ∈ b.support, AreAdjacentRoots Q i j →
      ∃ a c d : J, a ≠ c ∧ a ≠ d ∧ c ≠ d ∧
        u (swap a c) = weylGroup.ofIdx Q i ∧ u (swap a d) = weylGroup.ofIdx Q j := by
  intro i hi j hj h
  let x : b.support := ⟨i, hi⟩
  let y : b.support := ⟨j, hj⟩
  have hxy := typeA_adjacent_indices s hc (i := x) (j := y) h
  rcases hxy with hxy | hxy
  · have hv : (s x).succ = (s y).castSucc := Fin.ext hxy
    refine ⟨(s x).succ, (s x).castSucc, (s y).succ, ?_, ?_, ?_, ?_, ?_⟩
    · intro H; have := congrArg Fin.val H; simp at this
    · intro H; have := congrArg Fin.val H; simp at this; omega
    · intro H; have := congrArg Fin.val H; simp at this; omega
    · rw [swap_comm]; exact hu x
    · rw [hv]; exact hu y
  · have hv : (s y).succ = (s x).castSucc := Fin.ext hxy
    refine ⟨(s y).succ, (s x).succ, (s y).castSucc, ?_, ?_, ?_, ?_, ?_⟩
    · intro H; have := congrArg Fin.val H; simp at this; omega
    · intro H; have := congrArg Fin.val H; simp at this
    · intro H; have := congrArg Fin.val H; simp at this; omega
    · rw [hv]; exact hu x
    · rw [swap_comm]; exact hu y

/-- The finite-dimensional irreducible petite representations of the
specified Weyl group. -/
abbrev PetiteWeylObjects (b : Q.Base) : ObjectProperty (FDRep ℂ Q.weylGroup) :=
  fun σ ↦ Representation.IsIrreducible σ.ρ ∧ IsPetiteWeylRepresentation Q b σ.ρ

/-- Every permitted two-row Specht representation gives a petite
representation for the given type A Weyl identification. -/
def typeATwoRowPetiteWeylObject (b : Q.Base)
    (s₀ : b.support ≃ Fin n)
    (hc₀ : ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (s₀ i) (s₀ j))
    (u₀ : Equiv.Perm (Fin (n + 1)) ≃* Q.weylGroup)
    (hu₀ : ∀ i : b.support, u₀ (swap (s₀ i).castSucc (s₀ i).succ) = weylGroup.ofIdx Q i.val)
    (hG₂ : IsEmpty Q.EmbeddedG2) (k : Fin (r + 1)) :
    (PetiteWeylObjects b).FullSubcategory := by
  let ρ := (typeATwoRowFDRep n k.val).ρ
  have hirr : Representation.IsIrreducible ρ := by
    obtain ⟨k, hk⟩ := k
    cases k with
    | zero => exact trivialComplexRepresentation_irreducible
    | succ k =>
      apply twoRowDeletionKernel_irreducible
      rw [Fintype.card_fin]
      omega
  have hsign : ExcludesTripleSign ρ := by
    obtain ⟨k, hk⟩ := k
    cases k with
    | zero =>
      intro a c d _ _ _ v hv _
      let x : ℂ := v
      have hx : x = -x := hv
      have hz : x = 0 := by linear_combination (1 / 2 : ℂ) * hx
      exact hz
    | succ k => exact twoRowDeletionKernel_excludesTripleSign k
  exact ⟨FDRep.of (ρ.comp u₀.symm.toMonoidHom),
    (irreducible_comp_surjective_iff u₀.symm.toMonoidHom u₀.symm.surjective ρ).mpr hirr,
    isPetiteWeylRepresentation_of_excludesTripleSign b u₀ hG₂
      (typeA_adjacent_are_transpositions b s₀ hc₀ u₀ hu₀) ρ hsign⟩

set_option backward.isDefEq.respectTransparency false in
/-- Proposition 9.2 gives exactly the two-row parameters, for the
specified identification of the actual type A Weyl group. -/
def typeATwoRowPetiteWeylClassEquiv (b : Q.Base) (s : b.support ≃ Fin n)
    (hc : ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (s i) (s j))
    (u : Equiv.Perm (Fin (n + 1)) ≃* Q.weylGroup)
    (hu : ∀ i : b.support, u (swap (s i).castSucc (s i).succ) = weylGroup.ofIdx Q i.val)
    (hG₂ : IsEmpty Q.EmbeddedG2)
    (p : Fin r × Bool ↪ J) :
    Fin (r + 1) ≃ Quotient (isIsomorphicSetoid (PetiteWeylObjects b).FullSubcategory) := by
  classical
  let w := typeATwoRowPetiteWeylObject b s hc u hu hG₂
  apply Equiv.ofBijective (fun k ↦ Quotient.mk _ (w k))
  constructor
  · intro i j h
    obtain ⟨f⟩ := Quotient.exact h
    let f' := (PetiteWeylObjects b).ι.mapIso f
    let e := representationEquivOfFDRepIso f'
    have e' : Representation.Equiv (typeATwoRowFDRep n i.val).ρ
        (typeATwoRowFDRep n j.val).ρ := by
      refine Representation.Equiv.mk e.toLinearEquiv fun g ↦ ?_
      have he := e.toIntertwiningMap.isIntertwining' (u g)
      change e.toLinearEquiv.toLinearMap ∘ₗ (typeATwoRowFDRep n i.val).ρ (u.symm (u g)) =
        (typeATwoRowFDRep n j.val).ρ (u.symm (u g)) ∘ₗ e.toLinearEquiv.toLinearMap at he
      rw [u.symm_apply_apply] at he
      exact he
    apply Fin.ext
    exact typeATwoRowFDRep_degree_eq_of_equiv p (by omega) (by omega) e'
  · intro X
    obtain ⟨σ, rfl⟩ := Quotient.exists_rep X
    letI : Representation.IsIrreducible σ.obj.ρ := σ.property.1
    have h := petiteWeylRepresentation_typeA_of_weylEquiv s hc u hu σ.property.2
    let τ : Representation ℂ (Perm J) σ.obj := σ.obj.ρ.comp u.toMonoidHom
    let ρ (k : ℕ) : Representation ℂ (Perm J) (typeATwoRowFDRep n k) :=
      (typeATwoRowFDRep n k).ρ
    let rel := isIsomorphicSetoid (PetiteWeylObjects b).FullSubcategory
    have lift (k : Fin (r + 1))
        (e : Representation.Equiv τ (ρ k.val)) : Quotient.mk rel (w k) = Quotient.mk rel σ := by
      let e' : Representation.Equiv σ.obj.ρ (w k).obj.ρ :=
        Representation.Equiv.mk e.toLinearEquiv (fun g ↦ by
          have he := e.toIntertwiningMap.isIntertwining' (u.symm g)
          change e.toLinearEquiv.toLinearMap ∘ₗ σ.obj.ρ (u (u.symm g)) =
            ρ k.val (u.symm g) ∘ₗ e.toLinearEquiv.toLinearMap at he
          change e.toLinearEquiv.toLinearMap ∘ₗ σ.obj.ρ g =
            ρ k.val (u.symm g) ∘ₗ e.toLinearEquiv.toLinearMap
          simpa only [u.apply_symm_apply] using he)
      exact Quotient.sound ⟨(PetiteWeylObjects b).isoMk (fdRepIsoOfRepresentationEquiv e'.symm)⟩
    rcases h with h₀ | h₁
    · obtain ⟨e⟩ := h₀
      exact ⟨⟨0, by omega⟩, lift _ e⟩
    · obtain ⟨k, hk, ⟨e⟩⟩ := h₁
      exact ⟨⟨k + 1, by omega⟩, lift _ e⟩

end RootPairing

end Langlands.RealCoveringGroups

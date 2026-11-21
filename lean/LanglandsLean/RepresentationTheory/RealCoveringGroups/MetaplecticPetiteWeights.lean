import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentCharacterPetiteTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCentralQuotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactPhaseDimension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCSymplecticPetiteTable
import Mathlib.Order.Interval.Finset.Fin

/-!
Home node: unitary_shimura.metaplectic_determinant_twists.
# Determinant twists and highest weights for the metaplectic petite table

For a compact representation of the double cover, twisting by the inverse
of a genuine character trivializes the action of the covering kernel.
The Weyl multiplicity is carried to the spherical multiplicity of the
descended representation. For the determinant half-character the shift in
doubled highest weight is one in each coordinate.
-/

noncomputable section

set_option quotPrecheck false

open Matrix Representation
open scoped BigOperators ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

section Descent

variable {G G' V : Type*} [Group G] [Group G'] [AddCommGroup V] [Module ℂ V]
  (A K : Subgroup G) (A' K' : Subgroup G')

local notation "N" => K ⊓ Subgroup.normalizer (A : Set G)
local notation "N'" => K' ⊓ Subgroup.normalizer (A' : Set G')
local notation "M" => A ⊓ K
local notation "M'" => A' ⊓ K'
set_option quotPrecheck false in
local notation "W" => ↥N ⧸ A.subgroupOf N
set_option quotPrecheck false in
local notation "W'" => ↥N' ⧸ A'.subgroupOf N'
local notation "iM" => Subgroup.inclusion (inf_le_right : M ≤ K)
local notation "iM'" => Subgroup.inclusion (inf_le_right : M' ≤ K')
local notation "iN" => Subgroup.inclusion (inf_le_left : N ≤ K)
local notation "iN'" => Subgroup.inclusion (inf_le_left : N' ≤ K')
local notation "trivM" => Representation.trivial ℂ ↥M ℂ
local notation "trivK" => Representation.trivial ℂ ↥K ℂ

private theorem twist_twist_inverse (χ : K →* ℂˣ) (μ : Representation ℂ K V) :
    scalarCharacterTwist χ (scalarCharacterTwist χ⁻¹ μ) = μ := by
  ext k v
  change (χ k : ℂ) • ((↑((χ k)⁻¹) : ℂ) • μ k v) = μ k v
  rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

private theorem isIrreducible_twist (χ : K →* ℂˣ) (μ : Representation ℂ K V)
    [IsIrreducible μ] : IsIrreducible (scalarCharacterTwist χ μ) := by
  let e : Subrepresentation (scalarCharacterTwist χ μ) ≃o Subrepresentation μ :=
    { toFun := fun S ↦
        ⟨S.toSubmodule, fun g v hv ↦ by
          have h := S.toSubmodule.smul_mem (↑((χ g)⁻¹) : ℂ)
            (S.apply_mem_toSubmodule g hv)
          change (↑((χ g)⁻¹) : ℂ) • ((χ g : ℂ) • μ g v) ∈ S.toSubmodule at h
          rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h⟩
      invFun := fun S ↦
        ⟨S.toSubmodule, fun g v hv ↦
          S.toSubmodule.smul_mem (χ g : ℂ) (S.apply_mem_toSubmodule g hv)⟩
      left_inv := fun _ ↦ Subrepresentation.toSubmodule_injective rfl
      right_inv := fun _ ↦ Subrepresentation.toSubmodule_injective rfl
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder_iff.mpr inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- Descent by a scalar character and identification of the full Weyl
multiplicity, with projection on the compact Cartan and its normalizer.

The hypothesis on the kernel holds for a genuine representation and either
genuine determinant half-character of a double cover. -/
theorem exists_characterTwist_descend_with_weylMultiplicity
    (p : K →* K') (hp : Function.Surjective p) (hc : p.ker ≤ Subgroup.center ↥K)
    (m : ↥M →* ↥M') (hm : Function.Surjective m)
    (hM : ∀ x : ↥M, p (iM x) = iM' (m x))
    (q : ↥N →* ↥N') (w : W →* W') (hN : ∀ x : ↥N, p (iN x) = iN' (q x))
    (hW : ∀ x : ↥N, w (QuotientGroup.mk x) = QuotientGroup.mk (q x))
    (χ : K →* ℂˣ) (μ : Representation ℂ K V) [IsIrreducible μ]
    (hμ : ∀ z : p.ker, ∀ v, μ z.val v = (χ z.val : ℂ) • v) :
    let δ := scalarCharacterTwist (χ.comp iM) trivM
    let hδ : (scalarCharacterTwist χ trivK).comp iM = δ := rfl
    ∃ τ : Representation ℂ K' V, IsIrreducible τ ∧
      μ = scalarCharacterTwist χ (τ.comp p) ∧
      Nonempty ((compactMultiplicityRepresentation (μ := μ) hδ).Equiv
        ((compactMultiplicityRepresentation (μ := τ)
          (trivial_comp_cartan_inclusion A' K')).comp w)) := by
  intro δ hδ
  let μ' := scalarCharacterTwist χ⁻¹ μ
  let : IsIrreducible μ' := isIrreducible_twist K χ⁻¹ μ
  have hfix (z : p.ker) (v : V) : μ' z.val v = v := by
    change (↑((χ z.val)⁻¹) : ℂ) • μ z.val v = v
    rw [hμ, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ ↥K) μ'.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨τ, hτ, hτp⟩ :=
    exists_irreducible_descend_of_central_ker_fixed p hp hc μ' v hv (fun z ↦ hfix z v)
  have he : scalarCharacterTwist χ (τ.comp p) = μ := by
    rw [hτp]
    exact twist_twist_inverse K χ μ
  have f := sphericalCompactMultiplicityEquiv_of_surjectiveCartan A K A' K'
    p m hm hM q w hN hW τ
  let t := compactMultiplicityRepresentationEquivCharacterTwist A K χ
    (μ := τ.comp p) (trivial_comp_cartan_inclusion A K) hδ
  refine ⟨τ, hτ, he.symm, ?_⟩
  rw [← he]
  exact ⟨t.symm.trans f⟩

end Descent

section CoveringMultiplicity

variable {G C V : Type*} [Group G] [Group C] [AddCommGroup V] [Module ℂ V]
  (p : C →* G) (hp : Function.Surjective p) (A K : Subgroup G)

local notation "Ã" => A.comap p
local notation "K̃" => K.comap p
local notation "Μ" => A ⊓ K
local notation "Μ̃" => Ã ⊓ K̃
local notation "Ν" => K ⊓ Subgroup.normalizer (A : Set G)
local notation "Ν̃" => K̃ ⊓ Subgroup.normalizer (Ã : Set C)
local notation "j" => Subgroup.inclusion (inf_le_right : Μ̃ ≤ K̃)
local notation "pK" => p.subgroupComap K

set_option backward.isDefEq.respectTransparency false in
/-- For the actual preimages of the split Cartan and maximal compact
subgroup, descent by a genuine character carries the full multiplicity to
the spherical one along the canonical Weyl isomorphism.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
theorem exists_covering_characterTwist_descend_with_weylMultiplicity
    (hc : p.ker ≤ Subgroup.center C)
    (χ : K̃ →* ℂˣ) (μ : Representation ℂ K̃ V) [IsIrreducible μ]
    (hμ : ∀ z : (pK).ker, ∀ v, μ z.val v = (χ z.val : ℂ) • v) :
    let δ := scalarCharacterTwist (χ.comp j) (Representation.trivial ℂ ↥Μ̃ ℂ)
    let hδ : (scalarCharacterTwist χ (Representation.trivial ℂ ↥K̃ ℂ)).comp j = δ := rfl
    ∃ τ : Representation ℂ K V, IsIrreducible τ ∧
      μ = scalarCharacterTwist χ (τ.comp pK) ∧
      Nonempty ((compactMultiplicityRepresentation (μ := μ) hδ).Equiv
        ((compactMultiplicityRepresentation (μ := τ) (trivial_comp_cartan_inclusion A K)).comp
          (normalizerQuotientComapEquiv p hp A K).toMonoidHom)) := by
  have hpK : Function.Surjective pK := by
    intro u
    obtain ⟨v, hv⟩ := hp u.val
    exact ⟨⟨v, show p v ∈ K from hv ▸ u.property⟩, Subtype.ext hv⟩
  have hcK : (pK).ker ≤ Subgroup.center ↥K̃ := by
    intro z hz
    apply Subgroup.mem_center_iff.mpr
    intro g
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp (hc (congrArg Subtype.val hz)) g.val
  let m : ↥Μ̃ →* ↥Μ :=
    (p.comp Μ̃.subtype).codRestrict Μ (fun x ↦ x.property)
  have hm : Function.Surjective m := by
    intro u
    obtain ⟨v, hv⟩ := hp u.val
    have hA : p v ∈ A := hv ▸ u.property.1
    have hK : p v ∈ K := hv ▸ u.property.2
    exact ⟨⟨v, ⟨hA, hK⟩⟩, Subtype.ext hv⟩
  have hn : Ν̃ = (Ν).comap p := by
    rw [← Subgroup.comap_normalizer_eq_of_surjective A hp, Subgroup.comap_inf]
  let q : ↥Ν̃ →* ↥Ν :=
    (p.comp Ν̃.subtype).codRestrict Ν (fun x ↦ hn.le x.property)
  exact exists_characterTwist_descend_with_weylMultiplicity Ã K̃ A K
    pK hpK hcK m hm (fun _ ↦ rfl) q (normalizerQuotientComapEquiv p hp A K).toMonoidHom
    (fun _ ↦ rfl) (fun _ ↦ rfl) χ μ hμ

/-- A genuine compact type and any genuine character of the compact cover
have the same action on its covering kernel. -/
theorem compactCover_kernel_action_eq_genuine_character
    (D : RealCoveringGroup.AlgebraicDoubleCover G C) (K : Subgroup G)
    (μ : Representation ℂ (D.preimage K) V) (hμ : (preimageCover D K).IsGenuine μ)
    (χ : D.preimage K →* ℂˣ) (hχ : χ (preimageCover D K).z = -1) :
    ∀ z : (D.proj.subgroupComap K).ker, ∀ v, μ z.val v = (χ z.val : ℂ) • v := by
  intro z v
  have hz : (preimageCover D K).proj z.val = 1 := z.property
  rcases ((preimageCover D K).kernel_iff z.val).mp hz with hz | hz
  · simp [hz]
  · rw [hz, hχ]
    simpa using (show μ (preimageCover D K).z v = -v from hμ v)


end CoveringMultiplicity


section HighestWeightTuples

private theorem mem_iff_lt_card {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (hP : ∀ i j, i ≤ j → P j → P i) (i : Fin n) :
    P i ↔ i.val < (Finset.univ.filter P).card := by
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ Finset.univ.filter P := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP j i (Finset.mem_Iic.mp hj) hi⟩
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iic] at h
    omega
  · intro hi
    by_contra hn
    have hsub : Finset.univ.filter P ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      exact lt_of_not_ge (fun h ↦ hn (hP i j h (Finset.mem_filter.mp hj).2))
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iio] at h
    omega

private theorem mem_iff_sub_card_le {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (hP : ∀ i j, i ≤ j → P i → P j) (i : Fin n) :
    P i ↔ n - (Finset.univ.filter P).card ≤ i.val := by
  constructor
  · intro hi
    have hsub : Finset.Ici i ⊆ Finset.univ.filter P := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP i j (Finset.mem_Ici.mp hj) hi⟩
    have h := Finset.card_le_card hsub
    rw [Fin.card_Ici] at h
    omega
  · intro hi
    by_contra hn
    have hsub : Finset.univ.filter P ⊆ Finset.Ioi i := by
      intro j hj
      apply Finset.mem_Ioi.mpr
      exact lt_of_not_ge (fun h ↦ hn (hP j i h (Finset.mem_filter.mp hj).2))
    have h := Finset.card_le_card hsub
    rw [Fin.card_Ioi] at h
    have hii := i.isLt
    omega

private theorem eq_evenHighestWeight {n : ℕ} (positive : Bool) (m : Fin n → ℤ)
    (hm : Antitone m) (hw : ∀ i, m i = 0 ∨ m i = if positive then 2 else -2) :
    ∃ k ≤ n, m = symplecticEvenHighestWeight positive k := by
  classical
  let s := Finset.univ.filter fun i ↦ m i ≠ 0
  refine ⟨s.card, (Finset.card_filter_le _ _).trans_eq (by simp), ?_⟩
  funext i
  cases positive with
  | false =>
    have h (j l : Fin n) (hjl : j ≤ l) (hj : m j ≠ 0) : m l ≠ 0 := by
      have h₁ := hm hjl
      have h₂ := hw j
      simp at h₂
      omega
    have hi := mem_iff_sub_card_le (fun j ↦ m j ≠ 0) h i
    simp only [symplecticEvenHighestWeight, Bool.false_eq_true, if_false]
    split_ifs with hc
    · have hn := hi.mpr hc
      have hv := hw i
      simp at hv
      omega
    · exact not_not.mp (fun hh ↦ hc (hi.mp hh))
  | true =>
    have h (j l : Fin n) (hjl : j ≤ l) (hl : m l ≠ 0) : m j ≠ 0 := by
      have h₁ := hm hjl
      have h₂ := hw l
      simp at h₂
      omega
    have hi := mem_iff_lt_card (fun j ↦ m j ≠ 0) h i
    simp only [symplecticEvenHighestWeight, if_true]
    split_ifs with hc
    · have hn := hi.mpr hc
      have hv := hw i
      simp at hv
      omega
    · exact not_not.mp (fun hh ↦ hc (hi.mp hh))

private theorem eq_balancedHighestWeight {n : ℕ} (m : Fin n → ℤ)
    (hm : Antitone m) (hw : ∀ i, m i = -1 ∨ m i = 0 ∨ m i = 1)
    (he : (Finset.univ.filter fun i ↦ m i = 1).card =
      (Finset.univ.filter fun i ↦ m i = -1).card) :
    ∃ k, 2 * k ≤ n ∧ m = symplecticBalancedHighestWeight k := by
  classical
  let P := Finset.univ.filter fun i ↦ m i = 1
  let Q := Finset.univ.filter fun i ↦ m i = -1
  have hd : Disjoint P Q := Finset.disjoint_left.mpr fun i hi hj ↦ by
    have h₁ := (Finset.mem_filter.mp hi).2
    have h₂ := (Finset.mem_filter.mp hj).2
    omega
  have hc : (P ∪ Q).card ≤ n := by simpa using Finset.card_le_univ (P ∪ Q)
  rw [Finset.card_union_of_disjoint hd, ← show P.card = Q.card from he] at hc
  refine ⟨P.card, by omega, ?_⟩
  funext i
  have hp := mem_iff_lt_card (fun j ↦ m j = 1) (fun j l hjl hl ↦ by
    have h₁ := hm hjl
    have h₂ := hw j
    omega) i
  have hq := mem_iff_sub_card_le (fun j ↦ m j = -1) (fun j l hjl hj ↦ by
    have h₁ := hm hjl
    have h₂ := hw l
    omega) i
  change m i = 1 ↔ i.val < P.card at hp
  change m i = -1 ↔ n - Q.card ≤ i.val at hq
  rw [← show P.card = Q.card from he] at hq
  have h₁ := hw i
  simp only [symplecticBalancedHighestWeight]
  split_ifs <;> omega

/-- The two choices of shift of the linear petite table. The coordinate
bound is given in doubled highest weights, so that the shift has size one.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
theorem symplecticRelevantWeight_metaplectic_window_iff {n : ℕ} (positive : Bool)
    (m : Fin n → ℤ) :
    IsSymplecticRelevantWeight m ∧
      (∀ i, |2 * m i + (if positive then 1 else -1)| ≤ 4) ↔
      (∃ k, k ≤ n ∧ m = symplecticEvenHighestWeight (!positive) k) ∨
      (∃ k, 2 * k ≤ n ∧ m = symplecticBalancedHighestWeight k) := by
  constructor
  · rintro ⟨⟨s, k, hk, rfl⟩ | hb, h⟩
    · by_cases hz : k = 0
      · subst k
        refine Or.inl ⟨0, Nat.zero_le _, ?_⟩
        funext i
        cases s <;> cases positive <;>
          simp [symplecticEvenHighestWeight, i.isLt.not_ge]
      · have hk0 : 0 < k := Nat.pos_of_ne_zero hz
        have hn : 0 < n := by omega
        have hl : n - k < n := by omega
        cases positive <;> cases s
        · have hf := abs_le.mp (h (⟨n - k, hl⟩ : Fin n))
          simp [symplecticEvenHighestWeight] at hf
        · exact Or.inl ⟨k, hk, rfl⟩
        · exact Or.inl ⟨k, hk, rfl⟩
        · have hf := abs_le.mp (h (⟨0, hn⟩ : Fin n))
          simp [symplecticEvenHighestWeight, hk0] at hf
    · exact Or.inr hb
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · refine ⟨Or.inl ⟨!positive, k, hk, rfl⟩, fun i ↦ ?_⟩
      cases positive <;> simp [symplecticEvenHighestWeight] <;> split_ifs <;> norm_num
    · refine ⟨Or.inr ⟨k, hk, rfl⟩, fun i ↦ ?_⟩
      cases positive <;> simp [symplecticBalancedHighestWeight] <;> split_ifs <;> norm_num

end HighestWeightTuples

section LinearExhaustion

open scoped Matrix.Norms.Operator

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

local notation "J" => Fin n
local notation "K" => symplecticOrthogonalSubgroup J
local notation "A" => symplecticDiagonalMatrixSubgroup J
local notation "L" => Matrix J J ℂ
local notation "β" => (typeCCompactCoordinatePhase (ι := J))

variable [TopologicalSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup (Fin n))]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup (Fin n))]
  [T2Space ↥(symplecticOrthogonalSubgroup (Fin n))]

private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

private local instance : LieGroup I (minSmoothness ℝ 3) ↥(symplecticOrthogonalSubgroup (Fin n)) :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

local notation "Z" => (fun i : J ↦ rootCompactGenerator (I := I) (β i)
  (typeCCompactCoordinatePhase_zero i))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The three linear symplectic families exhaust the highest weights of
irreducible compact representations with a spherical multiplicity and the
long and short level-two bounds.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
theorem exists_symplecticRelevantWeight_of_spherical_phase_bounds
    (τ : FDRep ℂ K) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
    [Representation.IsIrreducible τ.ρ]
    (e : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential inferInstance τ.ρ hτ
      (Z i)).HasEigenvalue z → ‖z‖ ≤ 2)
    (α : ∀ i j : J, i ≠ j → ℝ → K)
    (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I ∞ (α i j hij))
    (h0α : ∀ i j hij, α i j hij 0 = 1)
    (hα : ∀ i j hij t, (α i j hij t).val =
      symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t))
    (hlα : ∀ i j hij z, (imaginaryFiniteRepresentationDifferential inferInstance τ.ρ hτ
      (rootCompactGenerator (α i j hij) (h0α i j hij))).HasEigenvalue z → ‖z‖ ≤ 2)
    (hf : Nontrivial (CompactMultiplicity A K (Representation.trivial ℂ ↥(A ⊓ K) ℂ) τ.ρ)) :
    ∃ m, IsSymplecticRelevantWeight m ∧ HasSymplecticCompactHighestWeight e τ hτ m := by
  classical
  let hV : Module.Finite ℂ τ := inferInstance
  let D (i : J) := finiteRepresentationDifferential hV τ.ρ hτ (Z i)
  let F := (complexifiedFiniteRepresentationLieHom hV τ.ρ hτ).comp e.symm.toLieHom
  let R : Representation ℂ ↥(A ⊓ K) τ := τ.ρ.comp (Subgroup.inclusion inf_le_right)
  let : Finite ↥(A ⊓ K) := finite_typeCCompactCartanIntersection
  let : Fintype ↥(A ⊓ K) := Fintype.ofFinite _
  let := hf
  obtain ⟨f, hf₀⟩ := exists_ne (0 : CompactMultiplicity A K
    (Representation.trivial ℂ ↥(A ⊓ K) ℂ) τ.ρ)
  obtain ⟨j, hj⟩ := exists_trivial_intertwiner_of_invariant_functional ↥(A ⊓ K) R f hf₀
  have hu : j 1 ∈ Representation.invariants R :=
    fun g ↦ (j.isIntertwining _ _ g 1).symm
  have hu₀ : j 1 ≠ 0 := fun h ↦ one_ne_zero (hj (h.trans (map_zero j).symm))
  let B := {m : J → ℤ // (∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2) ∧ ∀ i j, |m i - m j| ≤ 2}
  let Q (m : J → ℤ) := ⨅ i, (D i).eigenspace (-Complex.I * (m i : ℂ))
  have hfix : R.invariants = ⨆ m : B, Q m.val :=
    typeC_spherical_fixed_eq_iSup_phaseWeights_of_level_two hV τ.ρ hτ hs hl α hsα h0α hα hlα
  have hne : ∃ b : B, ∃ u ∈ Q b.val, u ≠ 0 := by
    by_contra! h
    have hz : (⨆ b : B, Q b.val) = ⊥ :=
      le_antisymm (iSup_le fun b u hu ↦ (Submodule.mem_bot ℂ).mpr (h b u hu)) bot_le
    rw [hfix, hz] at hu
    exact hu₀ ((Submodule.mem_bot ℂ).mp hu)
  obtain ⟨b, u, huQ, hu₀⟩ := hne
  have hphase (i : J) : D i u = (-Complex.I * (b.val i : ℂ)) • u :=
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp huQ i)
  by_cases hz : b.val = 0
  · have hzphase (i : J) : D i u = 0 := by simpa [hz] using hphase i
    obtain ⟨m, v, hv, hD, hU, hm, hentry, hcard⟩ :=
      typeC_exists_compactHighestWeightVector_of_zero_phaseWeight hV τ.ρ hτ e he hs hl
        α hsα h0α hα hlα u hu₀ hzphase
    obtain ⟨k, hk, rfl⟩ := eq_balancedHighestWeight m hm hentry hcard
    exact ⟨_, Or.inr ⟨k, hk, rfl⟩, v, hv, hD, hU⟩
  · let s : Equiv.Perm J := Tuple.sort (fun i ↦ (OrderDual.toDual (b.val i) : ℤᵒᵈ))
    let m := b.val ∘ s
    have hm : Antitone m := Tuple.monotone_sort (fun i ↦ (OrderDual.toDual (b.val i) : ℤᵒᵈ))
    obtain ⟨g, hg⟩ := typeCCompactNormalizerSignedPermutation_surjective
      (SemidirectProduct.inr s.symm)
    let inc : ↥(K ⊓ Subgroup.normalizer (A : Set (Matrix.symplecticGroup J ℝ))) →* ↥K :=
      Subgroup.inclusion inf_le_left
    let v := τ.ρ (inc g) u
    have hv : v ≠ 0 := by
      intro h
      apply hu₀
      calc
        u = τ.ρ ((inc g)⁻¹ * inc g) u := by simp
        _ = τ.ρ (inc g)⁻¹ v := by rw [map_mul]; rfl
        _ = 0 := by rw [h, map_zero]
    have hDv (i : J) : D i v = (-Complex.I * (m i : ℂ)) • v := by
      have h := typeC_normalizer_maps_jointPhaseWeight hV τ.ρ hτ hs g b.val u hphase i
      dsimp only at h
      have hg' : (typeCCompactNormalizerSignedPermutation g).right = s.symm := by rw [hg]; rfl
      rw [hg', Equiv.symm_symm] at h
      exact h
    have hdiag (i : J) (x : τ) : F (Matrix.single i i 1) x = Complex.I • D i x := by
      change complexifiedFiniteRepresentationLieHom hV τ.ρ hτ (e.symm (Matrix.single i i 1)) x = _
      rw [← he i, e.symm_apply_apply]
      rfl
    have hweight (b' : J → ℤ) (x : τ) :
        (∀ i, F (Matrix.single i i 1) x = (b' i : ℂ) • x) ↔
        (∀ i, D i x = (-Complex.I * (b' i : ℂ)) • x) := by
      simp only [hdiag]
      constructor
      · intro h i
        have hh := congrArg (fun w : τ ↦ -Complex.I • w) (h i)
        simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using hh
      · intro h i
        rw [h i, smul_smul, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    have hlevel (b' : J → ℤ) (x : τ) (hx : x ≠ 0)
        (hDx : ∀ i, F (Matrix.single i i 1) x = (b' i : ℂ) • x) :
        (∀ i, |b' i| ≤ 2) ∧ ∀ i j, |b' i - b' j| ≤ 2 :=
      typeC_integralPhaseWeight_level_bounds hV τ.ρ hτ hs hl α hsα h0α hα hlα
        b' x hx ((hweight _ _).mp hDx)
    have hD' := (hweight m v).mpr hDv
    have hnonzero : ∃ i, m i ≠ 0 := by
      by_contra! h
      apply hz
      funext i
      simpa [m] using h (s.symm i)
    have hs' : ∃ pos : Bool, (∀ i, m i = 0 ∨ m i = if pos then 2 else -2) ∧
        ∃ i, m i = if pos then 2 else -2 := by
      obtain ⟨i, hi⟩ := hnonzero
      have hentry (j : J) := b.property.1 (s j)
      have hspan (j : J) := abs_le.mp (b.property.2 (s i) (s j))
      change ∀ j, m j = -2 ∨ m j = 0 ∨ m j = 2 at hentry
      change ∀ j, -(2 : ℤ) ≤ m i - m j ∧ m i - m j ≤ 2 at hspan
      by_cases hp : m i = 2
      · refine ⟨true, ?_, ⟨i, hp⟩⟩
        intro j
        have := hentry j
        have := hspan j
        change m j = 0 ∨ m j = 2
        omega
      · refine ⟨false, ?_, ⟨i, ?_⟩⟩
        · intro j
          have := hentry i
          have := hentry j
          have := hspan j
          change m j = 0 ∨ m j = -2
          omega
        · change m i = -2
          have := hentry i
          omega
    obtain ⟨pos, hentries, hpos⟩ := hs'
    have hshift (i j : J) (hij : i < j) :
        let b' := m + Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ)
        ¬ ((∀ k, |b' k| ≤ 2) ∧ ∀ k l, |b' k - b' l| ≤ 2) := by
      cases pos
      · let b' := m + Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ)
        have hn : -b' = -m + Pi.single j (1 : ℤ) - Pi.single i (1 : ℤ) := by
          funext k
          simp only [b', Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
          ring
        have h := typeC_positiveRootShift_violates_phaseLevel (-m)
          (fun k ↦ by rcases hentries k with h | h <;> simp [h])
          (by obtain ⟨k, hk⟩ := hpos; exact ⟨k, by simp [hk]⟩)
          j i hij.ne.symm (neg_le_neg (hm hij.le))
        dsimp only at h
        rw [← hn] at h
        simpa only [Pi.neg_apply, abs_neg, neg_sub_neg, abs_sub_comm] using h
      · exact typeC_positiveRootShift_violates_phaseLevel m hentries hpos i j hij.ne (hm hij.le)
    let : LieRingModule L τ := LieRingModule.compLieHom _ F
    let : LieModule ℂ L τ := LieModule.compLieHom _ F
    have hU (i j : J) (hij : i < j) : F (Matrix.single i j 1) v = 0 := by
      by_contra hv'
      apply hshift i j hij
      exact hlevel _ _ hv' (matrixSingle_lie_of_diagonalWeight m v hD' i j)
    obtain ⟨k, hk, hmk⟩ := eq_evenHighestWeight pos m hm hentries
    exact ⟨m, Or.inl ⟨pos, k, hk, hmk⟩, v, hv, hD', hU⟩

end LinearExhaustion

section LinearMultiplicity

open scoped Matrix.Norms.Operator

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  [TopologicalSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup (Fin n))]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup (Fin n))]
  [CompactSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
  [ConnectedSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
  [T2Space ↥(symplecticOrthogonalSubgroup (Fin n))]

local notation "J" => Fin n
local notation "K" => symplecticOrthogonalSubgroup J
local notation "A" => symplecticDiagonalMatrixSubgroup J
local notation "L" => Matrix J J ℂ
local notation "β" => (typeCCompactCoordinatePhase (ι := J))
local notation "Z" => (fun i : J ↦ rootCompactGenerator (I := I) (β i)
  (typeCCompactCoordinatePhase_zero i))
local notation "F[" ρ "]" => compactMultiplicityRepresentation (μ := ρ)
  (trivial_comp_cartan_inclusion A K)
local notation "w" => (typeCCompactWeylEquiv (ι := J)).toMonoidHom
local notation "T[" k "]" => (signedSubsetRepresentation (ι := J) k).comp w
local notation "T₂[" k "]" => (twoRowDeletionKernel (ι := J) k).toRepresentation.comp
  (SemidirectProduct.rightHom.comp w)

private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

private local instance : LieGroup I (minSmoothness ℝ 3) ↥(symplecticOrthogonalSubgroup (Fin n)) :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

omit [CompactSpace ↥(symplecticOrthogonalSubgroup (Fin n))] in
private theorem exists_symplectic_multiplicityEquiv_of_highestWeight
    (e : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ L)
    (τ σ : FDRep ℂ K) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
    (hσ : IsSmoothFiniteRepresentation (I := I) inferInstance σ.ρ)
    [Representation.IsIrreducible τ.ρ] [Representation.IsIrreducible σ.ρ]
    (m : J → ℤ) (hτm : HasSymplecticCompactHighestWeight e τ hτ m)
    (hσm : HasSymplecticCompactHighestWeight e σ hσ m) :
    Nonempty ((F[τ.ρ]).Equiv (F[σ.ρ])) := by
  obtain ⟨v, hv, hvD, hvU⟩ := hτm
  obtain ⟨x, hx, hxD, hxU⟩ := hσm
  obtain ⟨f, _⟩ := exists_typeC_compactRepresentationEquiv_of_same_highestWeight
    inferInstance inferInstance τ.ρ σ.ρ hτ hσ e m v x hv hx hvD hxD hvU hxU
  exact ⟨compactMultiplicityRepresentationCongr (trivial_comp_cartan_inclusion A K) f⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- In either determinant twist, among the spherical linear highest
weights allowed by the shifted bound, the entire linear Weyl multiplicity
is the signed-subset module or the inflated two-row module of the indicated
degree. The zero-degree balanced module is the zero-degree signed-subset
module.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
theorem symplectic_multiplicity_of_metaplectic_highestWeight
    (e : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i : J, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hEntry : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val i j))
    (hβ : ∀ i : J, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    {η : Type*} (γ : η → ℝ → K) (hγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a))
    (h₀ : ∀ a, γ a 0 = 1)
    (p q : η → J ⊕ J) (hpq : ∀ a, p a ≠ q a) (c : η → ℝ) (hc : ∀ a, c a ≠ 0)
    (hExp : ∀ a t, (γ a t).val.val = NormedSpace.exp (t •
      (c a • symplecticMatrixRootVector (p a) (q a) -
        (c a)⁻¹ • symplecticMatrixRootVector (q a) (p a))))
    (τ : FDRep ℂ K) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
    [Representation.IsIrreducible τ.ρ] (positive : Bool) (m : J → ℤ)
    (hτm : HasSymplecticCompactHighestWeight e τ hτ m)
    (hm : IsSymplecticRelevantWeight m)
    (hbound : ∀ i, |2 * m i + (if positive then 1 else -1)| ≤ 4) :
    (∃ k, k ≤ n ∧ m = symplecticEvenHighestWeight (!positive) k ∧
      Nonempty ((F[τ.ρ]).Equiv T[k])) ∨
    (∃ k, 2 * (k + 1) ≤ n ∧ m = symplecticBalancedHighestWeight (k + 1) ∧
      Nonempty ((F[τ.ρ]).Equiv T₂[k])) := by
  rcases (symplecticRelevantWeight_metaplectic_window_iff positive m).mp ⟨hm, hbound⟩ with
    ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · obtain ⟨σ, hσ, hi, hσm, _, ⟨g⟩⟩ :=
      exists_symplecticEven_petite_with_signedSubset e he hEntry hβ γ hγ h₀ p q hpq c hc hExp
        (!positive) k hk
    let := hi
    obtain ⟨f⟩ := exists_symplectic_multiplicityEquiv_of_highestWeight e τ σ hτ hσ _ hτm hσm
    exact Or.inl ⟨k, hk, rfl, ⟨f.trans g⟩⟩
  · cases k with
    | zero =>
      have hzero : symplecticBalancedHighestWeight (n := n) 0 =
          symplecticEvenHighestWeight (!positive) 0 := by
        funext i
        cases positive <;>
          simp [symplecticEvenHighestWeight, symplecticBalancedHighestWeight, i.isLt.not_ge]
      have hτm' := hzero ▸ hτm
      obtain ⟨σ, hσ, hi, hσm, _, ⟨g⟩⟩ :=
        exists_symplecticEven_petite_with_signedSubset e he hEntry hβ γ hγ h₀ p q hpq c hc hExp
          (!positive) 0 (Nat.zero_le _)
      let := hi
      obtain ⟨f⟩ := exists_symplectic_multiplicityEquiv_of_highestWeight e τ σ hτ hσ _ hτm' hσm
      exact Or.inl ⟨0, Nat.zero_le _, hzero, ⟨f.trans g⟩⟩
    | succ k =>
      obtain ⟨σ, hσ, hi, hσm, _, ⟨g⟩⟩ :=
        exists_symplecticBalanced_petite_with_twoRow e he hEntry hβ γ hγ h₀ p q hpq c hc hExp
          k hk
      let := hi
      obtain ⟨f⟩ := exists_symplectic_multiplicityEquiv_of_highestWeight e τ σ hτ hσ _ hτm hσm
      exact Or.inr ⟨k, hk, rfl, ⟨f.trans g⟩⟩

end LinearMultiplicity


end Langlands.RealCoveringGroups

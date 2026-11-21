import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedCartanImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootLengthCommutatorParity

/-! # Root endpoint commutators and the normalized integral form

The integral form and its symmetry are derived from the normalized rational form.
The squares and signed conjugation give the normalized commutator on coroot
generators. Reduction of its exponent gives the formula in terms of metaplectic
roots.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open scoped commutatorElement

variable {I X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (P : RootPairing I ℚ X Y) [Fintype I] [P.IsRootSystem] [P.IsCrystallographic]
    (long : I) (t : I → ℤ)
    (ht : ∀ i, (t i : ℚ) * relativeRootLength P long i = 1)

/-- The normalized integral form on two coroot generators is the Cartan
integer weighted by the reciprocal relative squared root length. -/
theorem integralNormalizedCorootForm_apply_coroots (i j : I) :
    integralNormalizedCorootForm P long t ht (P.corootSpanMem ℤ i) (P.corootSpanMem ℤ j) =
      t i * P.pairingIn ℤ i j := by
  apply Int.cast_injective (α := ℚ)
  rw [cast_integralNormalizedCorootForm, Int.cast_mul]
  have hp : (P.pairingIn ℤ i j : ℚ) = P.toLinearMap (P.root i) (P.coroot j) :=
    P.algebraMap_pairingIn ℤ i j
  rw [hp]
  change normalizedCorootForm P long (P.coroot i) (P.coroot j) =
    (t i : ℚ) * P.toLinearMap (P.root i) (P.coroot j)
  have h : normalizedWeightToCoweight P long ((t i : ℚ) • P.root i) = P.coroot i := by
    rw [map_smul, normalizedWeightToCoweight_root, smul_smul, ht, one_smul]
  rw [← h, normalizedCorootForm_weightToCoweight, map_smul,
    LinearMap.smul_apply, smul_eq_mul]

/-- The integral normalized form inherits symmetry from its rational extension. -/
theorem integralNormalizedCorootForm_isSymm :
    (integralNormalizedCorootForm P long t ht).IsSymm := by
  constructor
  intro x y
  apply Int.cast_injective (α := ℚ)
  rw [cast_integralNormalizedCorootForm, cast_integralNormalizedCorootForm]
  exact (normalizedCorootForm_isSymm P long).eq x y

open scoped Classical in
/-- The square and conjugation identities give the normalized commutator on
coroot generators. -/
theorem commutatorElement_coroots_eq_normalized_of_squares
    {E : Type*} [Group E] (z : E) (hz : z ^ 2 = 1) (m : I → E)
    (hsq : ∀ i, m i ^ 2 = z ^ t i)
    (hconj : ∀ i j, m j * m i * (m j)⁻¹ =
      if Even (P.pairingIn ℤ i j) then m i else (m i)⁻¹)
    (i j : I) :
    ⁅m i, m j⁆ = z ^ integralNormalizedCorootForm P long t ht
      (P.corootSpanMem ℤ i) (P.corootSpanMem ℤ j) := by
  rw [integralNormalizedCorootForm_apply_coroots]
  exact commutatorElement_eq_zpow_of_signed_conjugation
    (m i) (m j) z (t i) (P.pairingIn ℤ i j) hz (hsq i) (hconj i j)

open scoped Classical in
/-- The normalized commutator on coroot generators specializes to the
Cartan-integer formula for metaplectic roots. -/
theorem commutatorElement_coroots_of_normalized
    {E : Type*} [Group E] (z : E) (hz : z ^ 2 = 1) (m : I → E)
    (metaplectic : I → Prop)
    (hmeta : ∀ i, metaplectic i ↔ ¬ (2 : ℤ) ∣ t i)
    (i j : I)
    (hcomm : ⁅m i, m j⁆ = z ^ integralNormalizedCorootForm P long t ht
      (P.corootSpanMem ℤ i) (P.corootSpanMem ℤ j)) :
    ⁅m i, m j⁆ = if metaplectic i ∧ metaplectic j then z ^ P.pairingIn ℤ i j else 1 := by
  have hsym : t i * P.pairingIn ℤ i j = t j * P.pairingIn ℤ j i := by
    rw [← integralNormalizedCorootForm_apply_coroots P long t ht i j,
      ← integralNormalizedCorootForm_apply_coroots P long t ht j i]
    exact (integralNormalizedCorootForm_isSymm P long t ht).eq _ _
  rw [hcomm, integralNormalizedCorootForm_apply_coroots]
  simpa only [hmeta] using
    zpow_rootLength_mul_eq_ite z hz (t i) (t j)
      (P.pairingIn ℤ i j) (P.pairingIn ℤ j i) hsym

open scoped Classical in
/-- The Cartan-integer commutator formula agrees with the normalized integral
form when metaplectic roots are exactly the odd reciprocal-length roots. -/
theorem commutatorElement_eq_integralNormalizedCorootForm
    {E : Type*} [Group E] (z : E) (hz : z ^ 2 = 1)
    (x : I → E) (metaplectic : I → Prop)
    (hmeta : ∀ i, metaplectic i ↔ ¬ (2 : ℤ) ∣ t i)
    (hcomm : ∀ i j, ⁅x i, x j⁆ =
      if metaplectic i ∧ metaplectic j then z ^ P.pairingIn ℤ i j else 1)
    (i j : I) :
    ⁅x i, x j⁆ = z ^ integralNormalizedCorootForm P long t ht
      (P.corootSpanMem ℤ i) (P.corootSpanMem ℤ j) := by
  classical
  have hsym : t i * P.pairingIn ℤ i j = t j * P.pairingIn ℤ j i := by
    rw [← integralNormalizedCorootForm_apply_coroots P long t ht i j,
      ← integralNormalizedCorootForm_apply_coroots P long t ht j i]
    exact (integralNormalizedCorootForm_isSymm P long t ht).eq _ _
  rw [hcomm, integralNormalizedCorootForm_apply_coroots]
  simpa only [hmeta] using
    (zpow_rootLength_mul_eq_ite z hz (t i) (t j)
      (P.pairingIn ℤ i j) (P.pairingIn ℤ j i) hsym).symm


omit [Fintype I] [P.IsRootSystem] [P.IsCrystallographic] in
/-- Coroot generators generate their integral lattice as an additive group. -/
theorem closure_range_corootSpanMem_eq_top :
    AddSubgroup.closure (Set.range (P.corootSpanMem ℤ)) = ⊤ := by
  apply top_unique
  intro x _
  let S := AddSubgroup.closure (Set.range (P.corootSpanMem ℤ))
  have h : ∀ y (hy : y ∈ P.corootSpan ℤ), (⟨y, hy⟩ : P.corootSpan ℤ) ∈ S := by
    intro y hy
    change y ∈ Submodule.span ℤ (Set.range P.coroot) at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact AddSubgroup.subset_closure ⟨i, rfl⟩
    | zero => exact S.zero_mem
    | add y z hy hz ihy ihz => exact S.add_mem ihy ihz
    | smul n y hy ih => exact S.zsmul_mem ih n
  exact h x x.property
end Langlands.RealCoveringGroups



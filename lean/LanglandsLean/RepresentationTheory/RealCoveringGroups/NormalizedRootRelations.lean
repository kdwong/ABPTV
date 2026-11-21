import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootHomomorphisms

/-!
# Relations for normalized rank-one homomorphisms

Home entry: `unitary_shimura.normalized_root_homomorphisms`.
-/

noncomputable section

open LieAlgebra LieModule
open scoped Matrix

namespace Langlands.RealCoveringGroups


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- An involution negating the split Cartan carries the normalized upper-root
condition to the lower-root condition. -/
theorem mem_rootSpace_sl2F_of_involution
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (a : LieSubalgebra ℝ L) [LieRing.IsNilpotent a]
    (θ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ X : a, θ (X : L) = -(X : L))
    (α : a → ℝ) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hE : φ sl2E ∈ weightSpace L α)
    (hθ : ∀ X, φ (sl2NegativeTranspose X) = θ (φ X)) :
    φ sl2F ∈ rootSpace a (-α) := by
  have hF : φ sl2F = -θ (φ sl2E) := by
    have h := hθ sl2E
    rw [sl2NegativeTranspose_E, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  apply weightSpace_le_genWeightSpace L (-α)
  apply (mem_weightSpace (M := L) _ _).mpr
  intro X
  have he := (mem_weightSpace (M := L) _ _).mp hE X
  change ⁅(X : L), φ sl2E⁆ = α X • φ sl2E at he
  change ⁅(X : L), φ sl2F⁆ = (-α) X • φ sl2F
  calc
    ⁅(X : L), φ sl2F⁆ = -θ ⁅-(X : L), φ sl2E⁆ := by
      rw [hF, lie_neg, θ.map_lie, map_neg, ha, neg_neg]
    _ = -θ ((-α X) • φ sl2E) := by rw [neg_lie, he, neg_smul]
    _ = (-α) X • φ sl2F := by rw [map_smul, hF, smul_neg]; rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Every real trace-zero two-by-two matrix is the indicated linear combination
of the standard generators. -/
theorem sl2_eq_generator_sum (X : SpecialLinear.sl (Fin 2) ℝ) :
    X = X.val 0 0 • sl2H + X.val 0 1 • sl2E + X.val 1 0 • sl2F := by
  have ht : Matrix.trace X.val = 0 := X.property
  have hdiag : X.val 1 1 = -X.val 0 0 := by
    rw [Matrix.trace, Fin.sum_univ_two] at ht
    change X.val 0 0 + X.val 1 1 = 0 at ht
    linarith
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2H, sl2E, sl2F, SpecialLinear.val_singleSubSingle,
      SpecialLinear.val_single, Matrix.single, hdiag]


end Langlands.RealCoveringGroups

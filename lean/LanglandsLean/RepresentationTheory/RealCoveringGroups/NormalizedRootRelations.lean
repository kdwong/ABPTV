import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.NormalizedRootHomomorphisms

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



end Langlands.RealCoveringGroups

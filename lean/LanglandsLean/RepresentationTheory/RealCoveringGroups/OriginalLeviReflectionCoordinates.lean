import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviRankOneLieHom

/-! # Simple reflection in the common Cartan coordinates -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The Levi reflection has the original ambient formula in the common
inducing coordinates.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem imaginaryLevi_reflectedParameter_in_cartanCoordinates
    {L J A : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [LieRing J] [LieAlgebra ℝ J] [AddCommGroup A] [Module ℝ A]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (b : LieSubalgebra ℝ J) [b.IsCartanSubalgebra] [FiniteDimensional ℝ J]
    (d : J →ₗ⁅ℝ⁆ L) (e : b ≃ₗ⁅ℝ⁆ a)
    (he : ∀ x : b, d (x : J) = (e x : L))
    (c : a ≃ₗ[ℝ] A)
    (α : a.root) (β : b.root) (hβ : ∀ x : b, β.1 x = α.1 (e x))
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : ∀ x : a, θ (x : L) = -(x : L))
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (hφ : φ ≠ 0)
    (hE : φ sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ X, φ (sl2NegativeTranspose X) = θ (φ X))
    (ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ J) (hψ : d (ψ sl2H) = φ sl2H)
    (hH : ψ sl2H ∈ b) (ξ : A →ₗ[ℝ] ℂ) :
    let cJ := e.toLinearEquiv.trans c
    let HJ := cJ ⟨ψ sl2H, hH⟩
    let βC := (Algebra.linearMap ℝ ℂ).comp ((β.1 : b →ₗ[ℝ] ℝ).comp cJ.symm.toLinearMap)
    let αC := (Algebra.linearMap ℝ ℂ).comp ((α.1 : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    ξ - ξ HJ • βC = ξ - ξ (c (IsKilling.coroot α.1)) • αC := by
  intro cJ HJ βC αC
  have hcor : e ⟨ψ sl2H, hH⟩ = IsKilling.coroot α.1 := by
    apply Subtype.ext
    exact (he ⟨ψ sl2H, hH⟩).symm.trans
      (hψ.trans (cartan_root_hom_H_eq_coroot a θ hθ α φ hφ hE hτ))
  have hHJ : HJ = c (IsKilling.coroot α.1) := congrArg c hcor
  have hroot : βC = αC := by
    apply LinearMap.ext
    intro y
    change (Algebra.linearMap ℝ ℂ) (β.1 (e.symm (c.symm y))) =
      (Algebra.linearMap ℝ ℂ) (α.1 (c.symm y))
    rw [hβ, e.apply_symm_apply]
  rw [hHJ, hroot]

end Langlands.RealCoveringGroups

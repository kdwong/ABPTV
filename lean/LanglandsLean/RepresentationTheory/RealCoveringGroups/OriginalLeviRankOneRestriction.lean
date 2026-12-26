import LanglandsLean.RepresentationTheory.RealCoveringGroups.BorelLieComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterGroupCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDifferential

/-! # Restriction of the original rank-one maps to the imaginary-parameter Levi -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)
local notation "S" => RealCoveringGroup.RealSL 2
local notation "IS" => 𝓘(ℝ, ℝ × ℝ × ℝ)

attribute [local instance] finiteDimensionalGroupLieAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- A rank-one Lie homomorphism for a root whose coroot parameter is real
has image in the Lie centralizer of the imaginary parameter.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem sl2_image_mem_imaginaryParameterCentralizer
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ν : a →ₗ[ℝ] ℂ) (α : a.root) (hα : (ν (IsKilling.coroot α.1)).im = 0)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (he : φ sl2E ∈ rootSpace a (α.1 : a → ℝ))
    (hf : φ sl2F ∈ rootSpace a (-(α.1 : a → ℝ))) :
    ∀ X, φ X ∈ imaginaryParameterCentralizer a ν := by
  let J := imaginaryParameterCentralizer a ν
  let H := imaginaryParameterElement a ν
  have hH : α.1 H = 0 :=
    (root_imaginaryParameterElement_eq_zero_iff a ν α.1 (a.isNonZero_coe_root α)).mpr hα
  have hE : φ sl2E ∈ J := by
    change ⁅(H : L), φ sl2E⁆ = 0
    have h := IsKilling.lie_eq_smul_of_mem_rootSpace he H
    change ⁅(H : L), φ sl2E⁆ = α.1 H • φ sl2E at h
    rw [hH, zero_smul] at h
    exact h
  have hF : φ sl2F ∈ J := by
    change ⁅(H : L), φ sl2F⁆ = 0
    have h := IsKilling.lie_eq_smul_of_mem_rootSpace hf H
    change ⁅(H : L), φ sl2F⁆ = (-α.1 H) • φ sl2F at h
    rw [hH, neg_zero, zero_smul] at h
    exact h
  have hD : φ sl2H ∈ J := by
    rw [← sl2_isSl2Triple.lie_e_f, φ.map_lie]
    exact J.lie_mem hE hF
  intro X
  have hX : φ X = X.val 0 0 • φ sl2H + X.val 0 1 • φ sl2E + X.val 1 0 • φ sl2F := by
    simpa only [map_add, map_smul] using congrArg φ (sl2_eq_generator_sum X)
  rw [hX]
  exact J.add_mem (J.add_mem (J.smul_mem _ hD) (J.smul_mem _ hE)) (J.smul_mem _ hF)

end Langlands.RealCoveringGroups

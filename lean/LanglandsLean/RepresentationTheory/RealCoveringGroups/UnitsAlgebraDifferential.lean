import LieGroups.LinearLieAlgebra
import LieGroups.HomomorphismLieAlgebra
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# The actual units differential under an original algebra homomorphism

Differentiate the literal commuting square with the original inclusions
of unit groups into their ambient algebras. The preferred units tangent
coordinates are those actual inclusion differentials.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance unitsAlgebraRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The original map on units is smooth and its actual differential is
the original algebra homomorphism in the actual units tangent coordinates.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem contMDiff_units_map_and_differential
    {A B : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [FiniteDimensional ℝ A] [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (f : A →ₐ[ℝ] B) :
    let u := Units.map f.toMonoidHom
    ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ u ∧
      ∀ Y : GroupLieAlgebra 𝓘(ℝ, A) Aˣ,
        LieGroups.unitsLieAlgebraEquiv
          (LieGroups.homLieDifferential (I := 𝓘(ℝ, A)) (J := 𝓘(ℝ, B)) u Y) =
        f (LieGroups.unitsLieAlgebraEquiv Y) := by
  dsimp only
  let u := Units.map f.toMonoidHom
  let F : A →L[ℝ] B := f.toLinearMap.toContinuousLinearMap
  have hA : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ (Units.val : Aˣ → A) := Units.contMDiff_val
  have hB : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, B) ∞ (Units.val : Bˣ → B) := Units.contMDiff_val
  have heq : (Units.val : Bˣ → B) ∘ u = F ∘ (Units.val : Aˣ → A) := rfl
  have hu : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ u := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    rw [heq]
    exact F.contMDiff.comp hA
  refine ⟨hu, ?_⟩
  intro Y
  have hr := mfderiv_comp_apply (I := 𝓘(ℝ, A)) (I' := 𝓘(ℝ, B)) (I'' := 𝓘(ℝ, B))
    (f := u) (g := Units.val) (1 : Aˣ)
    (hB.mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp)) Y
  have hl := mfderiv_comp_apply (I := 𝓘(ℝ, A)) (I' := 𝓘(ℝ, A)) (I'' := 𝓘(ℝ, B))
    (f := Units.val) (g := F) (1 : Aˣ)
    F.hasFDerivAt.hasMFDerivAt.mdifferentiableAt (hA.mdifferentiableAt (by simp)) Y
  rw [heq, map_one] at hr
  rw [F.hasFDerivAt.hasMFDerivAt.mfderiv] at hl
  have h := hr.symm.trans hl
  rw [← LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val,
    ← LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val] at h
  exact h

end Langlands.RealCoveringGroups

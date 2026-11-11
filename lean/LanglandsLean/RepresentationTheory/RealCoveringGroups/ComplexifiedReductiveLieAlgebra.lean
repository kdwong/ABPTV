import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieCentralRadical
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanRadical

/-!
# Complexification of the original reductive Lie algebra

Home node: unitary_shimura.complexified_reductive_lie_algebra.
The derived ideal is identified through scalar extension of its actual
inclusion. Its Killing form is transported by that same Lie equivalence.
Draft: verification is deferred until the remaining proof sources are ready.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

/-- Complexification preserves centrality of the solvable radical through
the actual scalar extension of the original derived ideal inclusion.

Blueprint: unitary_shimura.complexified_reductive_lie_algebra
-/
theorem hasCentralRadical_complexification
    {U : Type*} [LieRing U] [LieAlgebra ℝ U] [FiniteDimensional ℝ U]
    [HasCentralRadical ℝ U] : HasCentralRadical ℂ (ℂ ⊗[ℝ] U) := by
  let D := derivedSeries ℝ U 1
  let DC := derivedSeries ℂ (ℂ ⊗[ℝ] U) 1
  let f : (ℂ ⊗[ℝ] D) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] U) :=
    { toLinearMap := D.incl.toLinearMap.baseChange ℂ
      map_lie' {x y} := by
        exact (LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ) D.incl).map_lie x y }
  have hf : Function.Injective f :=
    injective_complexification_of_injective D.incl.toLinearMap Subtype.coe_injective
  have hr : f.range = DC.toLieSubalgebra := by
    apply LieSubalgebra.toSubmodule_injective
    change (D.incl.toLinearMap.baseChange ℂ).range = DC.toSubmodule
    dsimp only [DC]
    rw [derivedSeries_baseChange]
    rfl
  let : IsKilling ℝ D := isKilling_derivedSeries
  let : IsKilling ℂ (ℂ ⊗[ℝ] D) := isKilling_complexification
  let e := LieEquiv.ofInjective f hf
  have hk : IsKilling ℂ f.range := isKilling_of_equiv e
  have hkD : IsKilling ℂ DC := by
    have h (S : LieSubalgebra ℂ (ℂ ⊗[ℝ] U)) (hS : S = f.range) : IsKilling ℂ S := by
      subst S
      exact hk
    exact h DC.toLieSubalgebra hr.symm
  let : IsKilling ℂ DC := hkD
  exact hasCentralRadical_of_hasTrivialRadical_derivedSeries

/-- The actual compact fixed-image algebra has complexification with
central radical, permitting its original central Cartan directions.

Blueprint: unitary_shimura.complexified_reductive_lie_algebra
-/
theorem hasCentralRadical_complexification_of_fixed_image
    {U L : Type*} [LieRing U] [LieAlgebra ℝ U] [FiniteDimensional ℝ U]
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSemisimple ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (d : U →ₗ⁅ℝ⁆ L) (hd : Function.Injective d) (hfix : ∀ X, θ (d X) = d X) :
    HasCentralRadical ℂ (ℂ ⊗[ℝ] U) := by
  let : HasCentralRadical ℝ U := hasCentralRadical_of_fixed_image θ hθ d hd hfix
  exact hasCentralRadical_complexification

end Langlands.RealCoveringGroups

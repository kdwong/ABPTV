import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBLeftExteriorEmbedding
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBLeftExteriorConstituents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBPositiveCoordinateReindex
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleySphericalMultiplicity
/-! # The exterior representations in the positive compact factor

The exterior embedding obtained with finite ordinal coordinates descends to the special
orthogonal group in the original compact product. The middle Hodge eigenspace is selected in the
original ordered coordinates. -/
noncomputable section
open Matrix RealCoveringGroup Representation
open scoped ContDiff Manifold Matrix.Norms.Operator
namespace Langlands.RealCoveringGroups
open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
section CoordinateReindex
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
set_option backward.isDefEq.respectTransparency false in
/-- The exterior power of a coordinate change intertwines the
special orthogonal exterior representations. -/
def compactExteriorPower_coordinateReindexEquiv (e : I ≃ J) (k : ℕ) :
    (compactExteriorPowerRepresentation (ι := I) k).Equiv
      ((compactExteriorPowerRepresentation (ι := J) k).comp
        (specialOrthogonalReindex e).toMulEquiv.toMonoidHom) := by
  let f := LinearEquiv.funCongrLeft ℂ ℂ e.symm
  let E := LinearEquiv.ofBijective (exteriorPower.map k f.toLinearMap)
    ⟨exteriorPower.map_injective_field f.injective, exteriorPower.map_surjective f.surjective⟩
  refine Representation.Equiv.mk E (fun g ↦ ?_)
  let a : (I → ℂ) →ₗ[ℂ] (I → ℂ) := ((algebraMap ℝ ℂ).mapMatrix g.val).toLin'
  let b : (J → ℂ) →ₗ[ℂ] (J → ℂ) :=
    ((algebraMap ℝ ℂ).mapMatrix (specialOrthogonalReindex e g).val).toLin'
  have hb : b = f.toLinearMap.comp (a.comp f.symm.toLinearMap) := by
    change (Matrix.reindex e e ((algebraMap ℝ ℂ).mapMatrix g.val)).toLin' = _
    simpa only [LinearEquiv.funCongrLeft_symm, Equiv.symm_symm, f, a] using
      (Matrix.toLin'_reindex e e ((algebraMap ℝ ℂ).mapMatrix g.val))
  have h : f.toLinearMap.comp a = b.comp f.toLinearMap := by
    rw [hb]; ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  change (exteriorPower.map k f.toLinearMap).comp (exteriorPower.map k a) =
    (exteriorPower.map k b).comp (exteriorPower.map k f.toLinearMap)
  exact (exteriorPower.map_comp a f.toLinearMap).symm.trans
    ((congrArg (exteriorPower.map k) h).trans (exteriorPower.map_comp f.toLinearMap b))
end CoordinateReindex
end Langlands.RealCoveringGroups

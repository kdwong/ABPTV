import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration

/-!
# The differential of an actual represented curve

The home node is `unitary_shimura.linear_rank_one_integration`, in
`RepresentationTheory.RealCoveringGroups`. The source is the differential
comparison used before ABPTV (4.7), p. 711. The chain rule here is auxiliary
background, not a separately numbered theorem of the paper.

For every smooth curve through the original group identity, apply an
actual smooth finite-dimensional complex representation and regard its
values as continuous endomorphisms. The derivative at zero is the actual
representation differential applied to the curve's actual tangent vector.
No one-parameter law, exponential formula, or period is assumed.

## Conversion glossary

The map from units to the existing endomorphism algebra is `Units.val`.
The source tangent spaces and their manifold differentials are unchanged.
The existing units tangent equivalence and
`LinearMap.toContinuousLinearMap` express the same differential as a
complex endomorphism. All finite-dimensional completeness and smoothness
structures are the existing ones. No replacement representation, tangent
space, or Lie bracket is introduced.
-/

noncomputable section
open scoped Manifold ContDiff
namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false

section Representation

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

local instance representationCurveCompleteSpace : CompleteSpace V :=
  FiniteDimensional.complete ℂ V

local instance representationCurveLieGroupMinSmoothness : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

/-- The actual derivative of a smooth represented curve through the identity is the actual
representation differential applied to its tangent vector.

Blueprint: unitary_shimura.linear_rank_one_integration
-/
theorem hasDerivAt_smoothRepresentation_curve
    (R : G →* (V →L[ℂ] V)ˣ) (hR : ContMDiff I 𝓘(ℝ, V →L[ℂ] V) ∞ R)
    (c : ℝ → G) (hcSmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hc0 : c 0 = 1) :
    HasDerivAt (fun t : ℝ ↦ (R (c t) : V →L[ℂ] V))
      (LinearMap.toContinuousLinearMap
        (smoothRepresentationLieHom R hR (mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ)))) 0 := by
  let Y : GroupLieAlgebra I G := mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ)
  have hv : ContMDiff 𝓘(ℝ, V →L[ℂ] V) 𝓘(ℝ, V →L[ℂ] V) ∞
      (Units.val : (V →L[ℂ] V)ˣ → V →L[ℂ] V) := Units.contMDiff_val
  have hη := hv.comp (hR.comp hcSmooth)
  have hd := hη.mdifferentiableAt (x := 0) (by simp)
  have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I)
    (I'' := 𝓘(ℝ, V →L[ℂ] V)) (f := c) (g := Units.val ∘ R) 0
    ((hv.comp hR).mdifferentiableAt (by simp)) (hcSmooth.mdifferentiableAt (by simp)) (1 : ℝ)
  change @Eq (V →L[ℂ] V)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V →L[ℂ] V) (fun t ↦ (R (c t) : V →L[ℂ] V)) 0 (1 : ℝ))
    (mfderiv I 𝓘(ℝ, V →L[ℂ] V) (Units.val ∘ R) (c 0) Y) at hc
  let dval : G → E →L[ℝ] (V →L[ℂ] V) := fun g ↦
    mfderiv I 𝓘(ℝ, V →L[ℂ] V) (Units.val ∘ R) g
  have hb : @Eq (E →L[ℝ] (V →L[ℂ] V))
      (mfderiv I 𝓘(ℝ, V →L[ℂ] V) (Units.val ∘ R) (c 0))
      (mfderiv I 𝓘(ℝ, V →L[ℂ] V) (Units.val ∘ R) 1) :=
    congrArg dval hc0
  have hc' := hc.trans (congrArg (fun A : E →L[ℝ] (V →L[ℂ] V) ↦ A Y) hb)
  have hu := mfderiv_comp_apply (I := I) (I' := 𝓘(ℝ, V →L[ℂ] V))
    (I'' := 𝓘(ℝ, V →L[ℂ] V)) (f := R) (g := Units.val) (1 : G)
    (hv.mdifferentiableAt (by simp)) (hR.mdifferentiableAt (by simp)) Y
  change @Eq (V →L[ℂ] V)
    (mfderiv I 𝓘(ℝ, V →L[ℂ] V) (Units.val ∘ R) 1 Y)
    (mfderiv 𝓘(ℝ, V →L[ℂ] V) 𝓘(ℝ, V →L[ℂ] V) Units.val (R 1)
      (mfderiv I 𝓘(ℝ, V →L[ℂ] V) R 1 Y)) at hu
  let dUnitsVal : (V →L[ℂ] V)ˣ → (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) := fun u ↦
    mfderiv 𝓘(ℝ, V →L[ℂ] V) 𝓘(ℝ, V →L[ℂ] V) Units.val u
  have hub : @Eq ((V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V))
      (mfderiv 𝓘(ℝ, V →L[ℂ] V) 𝓘(ℝ, V →L[ℂ] V) Units.val (R 1))
      (mfderiv 𝓘(ℝ, V →L[ℂ] V) 𝓘(ℝ, V →L[ℂ] V) Units.val 1) :=
    congrArg dUnitsVal R.map_one
  have hu' := hu.trans (congrArg (fun A : (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) ↦
    A (mfderiv I 𝓘(ℝ, V →L[ℂ] V) R 1 Y)) hub)
  have hs := (mdifferentiableAt_iff_differentiableAt.mp hd).hasFDerivAt.hasDerivAt
  rw [← mfderiv_eq_fderiv] at hs
  have hfinal : @Eq (V →L[ℂ] V)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V →L[ℂ] V) (fun t ↦ (R (c t) : V →L[ℂ] V)) 0 (1 : ℝ))
      (LinearMap.toContinuousLinearMap (smoothRepresentationLieHom R hR Y)) := by
    apply (hc'.trans hu').trans
    exact (DFunLike.congr_fun
      (LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val (A := V →L[ℂ] V))
        (mfderiv I 𝓘(ℝ, V →L[ℂ] V) R 1 Y)).symm
  exact hfinal ▸ hs

end Representation

end Langlands.RealCoveringGroups

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The actual differential of the real-unit exponential

The home node is `tori.cocharacter_differential`, in `AlgebraicGroups.Tori`.
The positive exponential parameter is used in the diagonal coroot
comparison preceding ABPTV (4.7), p. 711. This elementary derivative is
auxiliary background, not a separately numbered assertion of the paper.

## Conversion glossary

The map is the ordinary real exponential regarded as a unit by its actual
nonvanishing proof. The source is the usual real line, and the target is
Mathlib's original real-unit manifold. Its actual chart is the original
inclusion into the real field. No replacement manifold, tangent-space
identification is introduced.
-/
noncomputable section


open scoped Manifold ContDiff

namespace Langlands.Tori

set_option backward.isDefEq.respectTransparency false

/-- The real exponential with values in the multiplicative group of real units. -/
def positiveUnit (t : ℝ) : ℝˣ := Units.mk0 (Real.exp t) (Real.exp_ne_zero t)

theorem positiveUnit_zero : positiveUnit 0 = 1 := by
  apply Units.ext
  exact Real.exp_zero

theorem contMDiff_positiveUnit : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ positiveUnit := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  exact Real.contDiff_exp.contMDiff

theorem positiveUnit_add (s t : ℝ) :
    positiveUnit (s + t) = positiveUnit s * positiveUnit t :=
  Units.ext (Real.exp_add s t)

theorem positiveUnit_log_sq (x : ℝˣ) :
    positiveUnit (Real.log ((x ^ 2 : ℝˣ) : ℝ)) = x ^ 2 := by
  apply Units.ext
  change Real.exp (Real.log ((x ^ 2 : ℝˣ) : ℝ)) = ((x ^ 2 : ℝˣ) : ℝ)
  exact Real.exp_log (by rw [Units.val_pow_eq_pow_val]; exact sq_pos_of_ne_zero x.ne_zero)

/-- The usual real exponential into the original real-unit manifold has derivative one at zero.

Blueprint: tori.cocharacter_differential
-/
theorem mfderiv_real_exp_unit_zero :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun t : ℝ ↦ Units.mk0 (Real.exp t) (Real.exp_ne_zero t)) 0 (1 : ℝ) = (1 : ℝ) := by
  have hv (u : ℝˣ) :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) u =
        ContinuousLinearMap.id ℝ ℝ := by
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (extChartAt 𝓘(ℝ, ℝ) u) u = _
    exact mfderiv_extChartAt_self
  have hvs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Units.val : ℝˣ → ℝ) :=
    Units.contMDiff_val
  have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
    (I'' := 𝓘(ℝ, ℝ)) (f := positiveUnit) (g := (Units.val : ℝˣ → ℝ)) 0
    (hvs.mdifferentiableAt (by simp))
    (contMDiff_positiveUnit.mdifferentiableAt (by simp)) (1 : ℝ)
  change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.exp 0) (1 : ℝ) = _ at hc
  rw [hv] at hc
  erw [mfderiv_eq_fderiv, (Real.hasDerivAt_exp (0 : ℝ)).hasFDerivAt.fderiv] at hc
  rw [Real.exp_zero] at hc
  have hspan : (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) (1 : ℝ) = (1 : ℝ) := by
    change (1 : ℝ) • (1 : ℝ) = (1 : ℝ)
    exact one_smul _ _
  have hc' := hc.symm.trans hspan
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) positiveUnit 0 (1 : ℝ) = (1 : ℝ) at hc'
  exact hc'

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N]

/-- The actual derivative of a smooth map along the real-unit exponential at zero is its
differential at the original unit one applied to the original tangent vector one.

Blueprint: tori.cocharacter_differential
-/
theorem mfderiv_comp_real_exp_unit_zero (f : ℝˣ → N)
    (hf : ContMDiff 𝓘(ℝ, ℝ) I ∞ f) :
    @Eq E
      (mfderiv 𝓘(ℝ, ℝ) I
        (fun t : ℝ ↦ f (Units.mk0 (Real.exp t) (Real.exp_ne_zero t))) 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I f (1 : ℝˣ) (1 : ℝ)) := by
  have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I)
    (f := positiveUnit) (g := f) 0
    (hf.mdifferentiableAt (by simp))
    (contMDiff_positiveUnit.mdifferentiableAt (by simp)) (1 : ℝ)
  change @Eq E
    (mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ f (positiveUnit t)) 0 (1 : ℝ))
    (mfderiv 𝓘(ℝ, ℝ) I f (positiveUnit 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) positiveUnit 0 (1 : ℝ))) at hc
  let df : ℝˣ → ℝ →L[ℝ] E := fun x ↦ mfderiv 𝓘(ℝ, ℝ) I f x
  have hb : df (positiveUnit 0) = df (1 : ℝˣ) := congrArg df positiveUnit_zero
  exact hc.trans (congrArg₂ (fun (A : ℝ →L[ℝ] E) (v : ℝ) ↦ A v)
    hb mfderiv_real_exp_unit_zero)

end Langlands.Tori

import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeARealRankOneSineMoments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Vector-valued covariance of the real rank-one kernel

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The real sine kernel satisfies the normalized Cartan and positive-root
integration identities for every positive real coroot parameter.
-/

noncomputable section

open MeasureTheory Real

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The real sine kernel satisfies the normalized Cartan and positive-root
integration identities for every positive real coroot parameter.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem realSineKernel_cartan_and_root_integrals_vector
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W] [CompleteSpace W]
    {s : ℝ} (hs : 0 < s) (F F' : ℝ → W)
    (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F') :
    ((∫ t in (0 : ℝ)..π, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
      ((((s + 1 : ℝ) : ℂ) * (Real.cos (2 * t) : ℂ)) • F t +
        (Real.sin (2 * t) : ℂ) • F' t)) =
      -((s - 1 : ℝ) : ℂ) •
        ∫ t in (0 : ℝ)..π, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) • F t) ∧
    ((∫ t in (0 : ℝ)..π, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
      (((((s + 1) / 2 : ℝ) : ℂ) * (Real.sin (2 * t) : ℂ)) • F t +
        (Real.sin t : ℂ) ^ 2 • F' t)) = 0) := by
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hF t).continuousAt
  let w (t : ℝ) : ℂ := (Real.sin t ^ (s - 1) : ℝ)
  let A (t : ℝ) := w t •
    ((((s + 1 : ℝ) : ℂ) * (Real.cos (2 * t) : ℂ)) • F t +
      (Real.sin (2 * t) : ℂ) • F' t)
  let B (t : ℝ) := w t • F t
  let E (t : ℝ) := w t •
    (((((s + 1) / 2 : ℝ) : ℂ) * (Real.sin (2 * t) : ℂ)) • F t +
      (Real.sin t : ℂ) ^ 2 • F' t)
  have hw : IntervalIntegrable w volume 0 π := intervalIntegrable_realSineKernel hs
  have hA : IntervalIntegrable A volume 0 π := hw.smul_continuousOn
    (show Continuous (fun t : ℝ ↦
      ((((s + 1 : ℝ) : ℂ) * (Real.cos (2 * t) : ℂ)) • F t +
        (Real.sin (2 * t) : ℂ) • F' t)) by fun_prop).continuousOn
  have hB : IntervalIntegrable B volume 0 π := hw.smul_continuousOn hFc.continuousOn
  have hE : IntervalIntegrable E volume 0 π := hw.smul_continuousOn
    (show Continuous (fun t : ℝ ↦
      (((((s + 1) / 2 : ℝ) : ℂ) * (Real.sin (2 * t) : ℂ)) • F t +
        (Real.sin t : ℂ) ^ 2 • F' t)) by fun_prop).continuousOn
  let b := Module.finBasis ℂ W
  have hL (l : W →L[ℂ] ℂ) (t : ℝ) :
      HasDerivAt (fun u : ℝ ↦ l (F u)) (l (F' t)) t :=
    (l.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hF t)
  have hℓ (l : W →L[ℂ] ℂ) : Continuous (fun t : ℝ ↦ l (F' t)) :=
    l.continuous.comp hF'
  constructor
  · apply b.repr.injective
    ext j
    let l : W →L[ℂ] ℂ := (b.coord j).toContinuousLinearMap
    change l (∫ t in (0 : ℝ)..π, A t) =
      l (-((s - 1 : ℝ) : ℂ) • ∫ t in (0 : ℝ)..π, B t)
    rw [map_smul, ← l.intervalIntegral_comp_comm hA, ← l.intervalIntegral_comp_comm hB]
    simp only [A, B, w, map_smul, map_add, smul_eq_mul]
    exact realSineKernel_cartan_integral hs _ _ (hL l) (hℓ l)
  · apply b.repr.injective
    ext j
    let l : W →L[ℂ] ℂ := (b.coord j).toContinuousLinearMap
    change l (∫ t in (0 : ℝ)..π, E t) = l 0
    rw [map_zero, ← l.intervalIntegral_comp_comm hE]
    simp only [E, w, map_smul, map_add, smul_eq_mul]
    exact realSineKernel_root_integral hs _ _ (hL l) (hℓ l)

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactConvolutionFiniteVectors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeARealRankOneSineMoments

/-! # The original compact rank-one operator for positive real parameters -/

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3400000 in
/-- The positive real sine kernel defines the original compact intertwiner
and has strictly positive mass on the constant line.

Blueprint: unitary_shimura.type_a_real_compact_rank_one_kernel
-/
theorem exists_compact_realSineKernel_intertwiner
    {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
    (C : Subgroup K) (r : ℝ → K) (hr : Continuous r)
    (hadd : ∀ s t, r (s + t) = r s * r t) (hpi : r Real.pi ∈ C)
    (hconj : ∀ m : C,
      (∀ t : ℝ, r t * (m : K) = (m : K) * r t) ∨
      (∀ t : ℝ, r t * (m : K) = (m : K) * r (-t))) {ν : ℝ} (hν : 0 < ν) :
    let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K)
      C.subtype (Representation.trivial ℂ C ℂ)
    let w (t : ℝ) : ℂ := (Real.sin t ^ (ν - 1) : ℝ)
    ∃ T : Representation.IntertwiningMap P.toRepresentation P.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val u =
        ∫ t in (0 : ℝ)..Real.pi, w t * f.val.val (r t * u)) ∧
      (∀ (v : P.toSubmodule), (∀ u : K, v.val.val u = 1) →
        T v = (∫ t in (0 : ℝ)..Real.pi, w t) • v) ∧
      (∫ t in (0 : ℝ)..Real.pi, w t) ≠ 0 := by
  intro P w
  have hleft (f : P.toSubmodule) (m : C) (u : K) :
      (∫ t in (0 : ℝ)..Real.pi, w t * f.val.val (r t * ((m : K) * u))) =
        ∫ t in (0 : ℝ)..Real.pi, w t * f.val.val (r t * u) := by
    have hf (c : C) (x : K) : f.val.val ((c : K) * x) = f.val.val x := f.val.property c x
    rcases hconj m with hplus | hminus
    · apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [← mul_assoc, hplus t, mul_assoc, hf]
    · let F (t : ℝ) := w t * f.val.val (r t * u)
      have hperiod : Function.Periodic (fun t : ℝ ↦ f.val.val (r t * u)) Real.pi := by
        intro t
        dsimp only
        rw [add_comm t Real.pi, hadd, mul_assoc]
        exact hf ⟨r Real.pi, hpi⟩ (r t * u)
      calc
        _ = ∫ t in (0 : ℝ)..Real.pi, F (Real.pi - t) := by
          apply intervalIntegral.integral_congr
          intro t _
          dsimp only [F, w]
          rw [Real.sin_pi_sub, ← mul_assoc, hminus t, mul_assoc, hf,
            show Real.pi - t = -t + Real.pi by ring]
          exact congrArg (_ * ·) (hperiod (-t)).symm
        _ = _ := by
          rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  have hw : IntervalIntegrable w volume 0 Real.pi := intervalIntegrable_realSineKernel hν
  obtain ⟨T, hT⟩ := exists_smooth_kFinite_compact_weightedConvolution_of_intervalIntegrable
    I C C (Representation.trivial ℂ C ℂ) (Representation.trivial ℂ C ℂ)
    r hr w 0 Real.pi hw LinearMap.id hleft
  refine ⟨T, hT, ?_, ?_⟩
  · intro v hv
    apply Subtype.ext
    apply Subtype.ext
    funext u
    rw [hT]
    change (∫ t in (0 : ℝ)..Real.pi, w t * v.val.val (r t * u)) =
      (∫ t in (0 : ℝ)..Real.pi, w t) * v.val.val u
    simp only [hv, mul_one]
  · change (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (ν - 1) : ℝ) : ℂ)) ≠ 0
    rw [intervalIntegral.integral_ofReal]
    exact_mod_cast (typeASineMoment_pos (s := ν - 1) (by linarith)).ne'

end Langlands.RealCoveringGroups

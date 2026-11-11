import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactConvolutionFiniteVectors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EvenSineKernelReflection
import Mathlib.Tactic

/-!
# The original compact rank-one integral on the same inducing carrier

The actual rotation addition, endpoint and signed conjugation identities
give the original inducing-intersection invariance. The integral is then
an actual compact intertwining linear map on the existing smooth
compact-finite coinduced space, nonzero on its constant spherical line.
Complex Lie intertwining is a further assertion, not a conclusion of
compact equivariance.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- Signed actual rotation conjugation proves original left invariance,
and hence constructs the actual compact kernel operator on the same
original smooth compact-finite inducing carrier.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_compact_evenSineKernel_intertwiner
    {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
    (C : Subgroup K) (r : ℝ → K) (hr : Continuous r)
    (hadd : ∀ s t, r (s + t) = r s * r t) (hpi : r Real.pi ∈ C)
    (hconj : ∀ m : C,
      (∀ t : ℝ, r t * (m : K) = (m : K) * r t) ∨
      (∀ t : ℝ, r t * (m : K) = (m : K) * r (-t))) (n : ℕ) :
    let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K)
      C.subtype (Representation.trivial ℂ C ℂ)
    ∃ T : Representation.IntertwiningMap P.toRepresentation P.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val u =
        ∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
          f.val.val (r t * u)) ∧
      (∀ (v : P.toSubmodule), (∀ u : K, v.val.val u = 1) →
        T v = (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n)) • v) ∧
      (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n)) ≠ 0 := by
  classical
  dsimp only
  let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K)
    C.subtype (Representation.trivial ℂ C ℂ)
  have hleft (f : P.toSubmodule) (m : C) (u : K) :
      (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
        f.val.val (r t * ((m : K) * u))) =
      ∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
        f.val.val (r t * u) := by
    have hf (c : C) (x : K) : f.val.val ((c : K) * x) = f.val.val x :=
      f.val.property c x
    rcases hconj m with hplus | hminus
    · apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [← mul_assoc, hplus t, mul_assoc, hf]
    · have hperiod : Function.Periodic (fun t : ℝ ↦ f.val.val (r t * u)) Real.pi := by
        intro t
        dsimp only
        rw [add_comm t Real.pi, hadd, mul_assoc]
        exact hf ⟨r Real.pi, hpi⟩ (r t * u)
      calc
        (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
            f.val.val (r t * ((m : K) * u))) =
          ∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
            f.val.val (r (-t) * u) := by
              apply intervalIntegral.integral_congr
              intro t _
              dsimp only
              rw [← mul_assoc, hminus t, mul_assoc, hf]
        _ = _ := evenSineKernel_integral_neg_of_periodic n _ hperiod
  have hw : Continuous (fun t : ℝ ↦ (Real.sin t : ℂ) ^ (2 * n)) :=
    (Complex.continuous_ofReal.comp Real.continuous_sin).pow _
  obtain ⟨T, hT⟩ := exists_smooth_kFinite_compact_convolution I C C r hr
    (fun t : ℝ ↦ (Real.sin t : ℂ) ^ (2 * n)) hw 0 Real.pi hleft
  refine ⟨T, hT, ?_, evenSineKernel_complex_mass_ne_zero n⟩
  intro v hv
  apply Subtype.ext
  apply Subtype.ext
  funext u
  rw [hT]
  change (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
    v.val.val (r t * u)) =
      (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n)) * v.val.val u
  simp only [hv, mul_one]

end Langlands.RealCoveringGroups

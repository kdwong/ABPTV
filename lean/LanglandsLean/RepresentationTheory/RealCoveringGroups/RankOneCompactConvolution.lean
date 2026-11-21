import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneEvenSineKernels
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactIntervalDifferentiation

/-!
# The actual compact rank-one convolution differential identities

The original even sine kernel commutes with differentiation and has the
exact Cartan and symmetric-generator reflection formulas at every
positive odd integral parameter. These are scalar integral identities;
their application to the original group actions remains explicit.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open MeasureTheory

namespace Langlands.RealCoveringGroups

/-- Differentiation of the actual shifted compact kernel integral is
the same integral of the actual shifted derivative.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasDerivAt_evenSineKernel_convolution
    (n : ℕ) (F F' : ℝ → ℂ) (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F')
    (θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∫ t in (0 : ℝ)..Real.pi,
      (Real.sin t : ℂ) ^ (2 * n) * F (x + t))
      (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) * F' (θ + t)) θ := by
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hF t).continuousAt
  apply hasDerivAt_intervalIntegral_of_joint_continuous
    (fun x t ↦ (Real.sin t : ℂ) ^ (2 * n) * F (x + t))
    (fun x t ↦ (Real.sin t : ℂ) ^ (2 * n) * F' (x + t))
    (by fun_prop) (by fun_prop) ?_ (0 : ℝ) Real.pi θ
  intro x t
  simpa only [mul_one] using
    ((hF (x + t)).comp x ((hasDerivAt_id x).add_const t)).const_mul
      ((Real.sin t : ℂ) ^ (2 * n))

set_option maxHeartbeats 1800000 in
/-- The symmetric rank-one generator has the exact zero-angle integral
identity obtained from twice the positive-root identity minus the compact one.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem evenSineKernel_symmetric_integral
    (n : ℕ) (F F' : ℝ → ℂ) (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F') :
    (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
      ((((2 * n + 2 : ℕ) : ℂ) * (Real.sin (2 * t) : ℂ)) * F t -
        (Real.cos (2 * t) : ℂ) * F' t)) =
      -(∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) * F' t) := by
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hF t).continuousAt
  let E := fun t : ℝ ↦ (Real.sin t : ℂ) ^ (2 * n) *
    ((((n + 1 : ℕ) : ℂ) * (Real.sin (2 * t) : ℂ)) * F t +
      (Real.sin t : ℂ) ^ 2 * F' t)
  let Z := fun t : ℝ ↦ (Real.sin t : ℂ) ^ (2 * n) * F' t
  have hEc : Continuous E := by fun_prop
  have hZc : Continuous Z := by fun_prop
  have hE : (∫ t in (0 : ℝ)..Real.pi, E t) = 0 :=
    evenSineKernel_root_integral n F F' hF hF'
  have hfun : (fun t : ℝ ↦ (Real.sin t : ℂ) ^ (2 * n) *
      ((((2 * n + 2 : ℕ) : ℂ) * (Real.sin (2 * t) : ℂ)) * F t -
        (Real.cos (2 * t) : ℂ) * F' t)) = fun t ↦ 2 * E t - Z t := by
    funext t
    have hsc : (Real.sin t : ℂ) ^ 2 + (Real.cos t : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq t
    have hcos : (Real.cos (2 * t) : ℂ) = 1 - 2 * (Real.sin t : ℂ) ^ 2 := by
      rw [Real.cos_two_mul]
      push_cast
      linear_combination (2 : ℂ) * hsc
    dsimp only [E, Z]
    rw [hcos]
    push_cast
    ring
  rw [hfun, intervalIntegral.integral_sub
    ((hEc.intervalIntegrable (0 : ℝ) Real.pi).const_mul (2 : ℂ))
    (hZc.intervalIntegrable (0 : ℝ) Real.pi), intervalIntegral.integral_const_mul,
    hE, mul_zero, zero_sub]

set_option maxHeartbeats 3000000 in
/-- The actual compact convolution has both original scalar differential
reflection identities at every angle and every positive odd integral
parameter. Differentiation is the preceding actual integral formula.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem evenSineKernel_compact_differential_covariance
    (n : ℕ) (F F' : ℝ → ℂ) (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F')
    (θ : ℝ) :
    ((∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
      ((((2 * n + 2 : ℕ) : ℂ) * (Real.cos (2 * (θ + t)) : ℂ)) * F (θ + t) +
        (Real.sin (2 * (θ + t)) : ℂ) * F' (θ + t))) =
      -((2 * n : ℕ) : ℂ) * (Real.cos (2 * θ) : ℂ) *
        (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) * F (θ + t)) +
      (Real.sin (2 * θ) : ℂ) *
        (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) * F' (θ + t))) ∧
    ((∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
      ((((2 * n + 2 : ℕ) : ℂ) * (Real.sin (2 * (θ + t)) : ℂ)) * F (θ + t) -
        (Real.cos (2 * (θ + t)) : ℂ) * F' (θ + t))) =
      -((2 * n : ℕ) : ℂ) * (Real.sin (2 * θ) : ℂ) *
        (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) * F (θ + t)) -
      (Real.cos (2 * θ) : ℂ) *
        (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) * F' (θ + t))) := by
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hF t).continuousAt
  let Fθ := fun t : ℝ ↦ F (θ + t)
  let Fθ' := fun t : ℝ ↦ F' (θ + t)
  have hFθ (t : ℝ) : HasDerivAt Fθ (Fθ' t) t := by
    simpa only [mul_one] using (hF (θ + t)).comp t ((hasDerivAt_id t).const_add θ)
  have hFθ' : Continuous Fθ' := by fun_prop
  let H := fun t : ℝ ↦ (Real.sin t : ℂ) ^ (2 * n) *
    ((((2 * n + 2 : ℕ) : ℂ) * (Real.cos (2 * t) : ℂ)) * Fθ t +
      (Real.sin (2 * t) : ℂ) * Fθ' t)
  let X := fun t : ℝ ↦ (Real.sin t : ℂ) ^ (2 * n) *
    ((((2 * n + 2 : ℕ) : ℂ) * (Real.sin (2 * t) : ℂ)) * Fθ t -
      (Real.cos (2 * t) : ℂ) * Fθ' t)
  have hHc : Continuous H := by fun_prop
  have hXc : Continuous X := by fun_prop
  have hH := evenSineKernel_cartan_integral n Fθ Fθ' hFθ hFθ'
  have hX := evenSineKernel_symmetric_integral n Fθ Fθ' hFθ hFθ'
  have hfunH : (fun t : ℝ ↦ (Real.sin t : ℂ) ^ (2 * n) *
      ((((2 * n + 2 : ℕ) : ℂ) * (Real.cos (2 * (θ + t)) : ℂ)) * F (θ + t) +
        (Real.sin (2 * (θ + t)) : ℂ) * F' (θ + t))) =
        fun t ↦ (Real.cos (2 * θ) : ℂ) * H t - (Real.sin (2 * θ) : ℂ) * X t := by
    funext t
    dsimp only [H, X, Fθ, Fθ']
    rw [show 2 * (θ + t) = 2 * θ + 2 * t by ring, Real.cos_add, Real.sin_add]
    push_cast
    ring
  have hfunX : (fun t : ℝ ↦ (Real.sin t : ℂ) ^ (2 * n) *
      ((((2 * n + 2 : ℕ) : ℂ) * (Real.sin (2 * (θ + t)) : ℂ)) * F (θ + t) -
        (Real.cos (2 * (θ + t)) : ℂ) * F' (θ + t))) =
        fun t ↦ (Real.sin (2 * θ) : ℂ) * H t + (Real.cos (2 * θ) : ℂ) * X t := by
    funext t
    dsimp only [H, X, Fθ, Fθ']
    rw [show 2 * (θ + t) = 2 * θ + 2 * t by ring, Real.sin_add, Real.cos_add]
    push_cast
    ring
  constructor
  · rw [hfunH, intervalIntegral.integral_sub
      ((hHc.intervalIntegrable (0 : ℝ) Real.pi).const_mul _)
      ((hXc.intervalIntegrable (0 : ℝ) Real.pi).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hH, hX]
    ring
  · rw [hfunX, intervalIntegral.integral_add
      ((hHc.intervalIntegrable (0 : ℝ) Real.pi).const_mul _)
      ((hXc.intervalIntegrable (0 : ℝ) Real.pi).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hH, hX]
    ring

end Langlands.RealCoveringGroups

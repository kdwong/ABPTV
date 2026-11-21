import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneEvenSineKernels
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeARealRankOneSineMoments
import Mathlib.RepresentationTheory.Basic

/-! # The compact rank-one integral on the spherical weights zero and ±two -/

noncomputable section

open MeasureTheory Module

namespace Langlands.RealCoveringGroups

set_option maxHeartbeats 950000 in
/-- The two nontrivial spherical level-two weights have the same scalar
for the compact integral at a positive odd parameter.

Blueprint: unitary_shimura.type_a_rank_one_level_two_kernel
-/
theorem evenSineKernel_weight_two_integrals (n : ℕ) (k : ℝ) (hk : k = 2 ∨ k = -2) :
    (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
      Complex.exp ((↑(k * t) : ℂ) * Complex.I)) =
      -((n : ℂ) / ((n : ℂ) + 1)) * ∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) := by
  let w (t : ℝ) : ℂ := (Real.sin t : ℂ) ^ (2 * n)
  let C (t : ℝ) : ℂ := w t * (Real.cos (2 * t) : ℂ)
  let S (t : ℝ) : ℂ := w t * (Real.sin (2 * t) : ℂ)
  let M := ∫ t in (0 : ℝ)..Real.pi, w t
  have hC : Continuous C := by dsimp [C, w]; fun_prop
  have hS : Continuous S := by dsimp [S, w]; fun_prop
  have hSsym (t : ℝ) : S (Real.pi - t) = -S t := by
    simp only [S, w, Real.sin_pi_sub, Real.sin_two_mul, Real.cos_pi_sub]
    push_cast
    ring
  have hs := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := Real.pi) S Real.pi
  simp only [sub_self, sub_zero, hSsym, intervalIntegral.integral_neg] at hs
  have hs₀ : (∫ t in (0 : ℝ)..Real.pi, S t) = 0 := by
    have he : (∫ t in (0 : ℝ)..Real.pi, S t) = -(∫ t in (0 : ℝ)..Real.pi, S t) := hs.symm
    linear_combination he / 2
  have hc := evenSineKernel_cartan_integral n (fun _ ↦ 1) (fun _ ↦ 0)
    (fun t ↦ hasDerivAt_const t (1 : ℂ)) continuous_const
  simp only [mul_one, mul_zero, add_zero] at hc
  have hc' (t : ℝ) : w t * (((2 * n + 2 : ℕ) : ℂ) * (Real.cos (2 * t) : ℂ)) =
      ((2 * n + 2 : ℕ) : ℂ) * C t := by dsimp only [C]; ring
  change (∫ t in (0 : ℝ)..Real.pi, w t * (((2 * n + 2 : ℕ) : ℂ) *
    (Real.cos (2 * t) : ℂ))) = -((2 * n : ℕ) : ℂ) * M at hc
  simp_rw [hc', intervalIntegral.integral_const_mul] at hc
  push_cast at hc
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have hc₀ : (∫ t in (0 : ℝ)..Real.pi, C t) = -((n : ℂ) / ((n : ℂ) + 1)) * M := by
    apply mul_left_cancel₀ hn
    calc
      ((n : ℂ) + 1) * (∫ t in (0 : ℝ)..Real.pi, C t) = -(n : ℂ) * M := by
        linear_combination hc / 2
      _ = _ := by field_simp
  obtain ⟨a, ha⟩ : ∃ a : ℂ, ∀ t : ℝ,
      w t * Complex.exp ((↑(k * t) : ℂ) * Complex.I) = C t + a * S t := by
    rcases hk with rfl | rfl
    · refine ⟨Complex.I, fun t ↦ ?_⟩
      rw [Complex.exp_ofReal_mul_I]
      dsimp only [C, S]
      ring
    · refine ⟨-Complex.I, fun t ↦ ?_⟩
      rw [Complex.exp_ofReal_mul_I, neg_mul, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      dsimp only [C, S]
      ring
  change (∫ t in (0 : ℝ)..Real.pi, w t * Complex.exp ((↑(k * t) : ℂ) * Complex.I)) = _
  simp_rw [ha]
  rw [intervalIntegral.integral_add (hC.intervalIntegrable 0 Real.pi)
    ((hS.intervalIntegrable 0 Real.pi).const_mul a), intervalIntegral.integral_const_mul,
    hs₀, mul_zero, add_zero, hc₀]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
private theorem bijective_weightedConvolution_of_level_two_coefficients
    {K V : Type*} [Group K] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [CompleteSpace V]
    (μ : Representation ℂ K V) (r : ℝ → K)
    (hweights : ∀ v : V, ∃ v₀ vPos vNeg : V, v = v₀ + vPos + vNeg ∧
      (∀ t : ℝ, μ (r t) v₀ = v₀) ∧
      (∀ t : ℝ, μ (r t) vPos = Complex.exp ((↑(2 * t) : ℂ) * Complex.I) • vPos) ∧
      ∀ t : ℝ, μ (r t) vNeg = Complex.exp ((↑(-2 * t) : ℂ) * Complex.I) • vNeg)
    (w : ℝ → ℂ) (hw : IntervalIntegrable w volume 0 Real.pi)
    (c : ℂ) (hM : (∫ t in (0 : ℝ)..Real.pi, w t) ≠ 0) (hc : c ≠ 0)
    (hcoeff : ∀ k : ℝ, k = 2 ∨ k = -2 →
      (∫ t in (0 : ℝ)..Real.pi, w t * Complex.exp ((↑(k * t) : ℂ) * Complex.I)) = c) :
    Function.Bijective (fun v : V ↦ ∫ t in (0 : ℝ)..Real.pi,
      w t • μ (r t) v) := by
  let M := ∫ t in (0 : ℝ)..Real.pi, w t
  have hM' : M ≠ 0 := hM
  have hcont (v : V) : Continuous (fun t : ℝ ↦ μ (r t) v) := by
    obtain ⟨v₀, vPos, vNeg, rfl, h₀, hPos, hNeg⟩ := hweights v
    simp_rw [map_add, h₀, hPos, hNeg]
    fun_prop
  have hi (v : V) : IntervalIntegrable (fun t : ℝ ↦ w t • μ (r t) v) volume 0 Real.pi :=
    hw.smul_continuousOn (hcont v).continuousOn
  let T : V →ₗ[ℂ] V :=
    { toFun := fun v ↦ ∫ t in (0 : ℝ)..Real.pi, w t • μ (r t) v
      map_add' := fun u v ↦ by
        simp_rw [map_add, smul_add]
        exact intervalIntegral.integral_add (hi u) (hi v)
      map_smul' := fun a v ↦ by
        simp_rw [map_smul, smul_comm (w _) a]
        exact intervalIntegral.integral_smul a _ }
  have hT₀ (v : V) (hv : ∀ t : ℝ, μ (r t) v = v) : T v = M • v := by
    change (∫ t in (0 : ℝ)..Real.pi, w t • μ (r t) v) = M • v
    simp_rw [hv, intervalIntegral.integral_smul_const, M]
  have hT₂ (v : V) (k : ℝ) (hk : k = 2 ∨ k = -2)
      (hv : ∀ t : ℝ, μ (r t) v = Complex.exp ((↑(k * t) : ℂ) * Complex.I) • v) :
      T v = c • v := by
    change (∫ t in (0 : ℝ)..Real.pi, w t • μ (r t) v) = c • v
    simp_rw [hv, smul_smul, intervalIntegral.integral_smul_const]
    rw [hcoeff k hk]
  change Function.Bijective T
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro v hv
    obtain ⟨v₀, vPos, vNeg, rfl, h₀, hPos, hNeg⟩ := hweights v
    have he : M • v₀ + c • vPos + c • vNeg = 0 := by
      simpa only [LinearMap.mem_ker, map_add, hT₀ _ h₀, hT₂ _ 2 (Or.inl rfl) hPos,
        hT₂ _ (-2) (Or.inr rfl) hNeg] using hv
    let Q := μ (r (Real.pi / 2))
    have hQPos : Q vPos = -vPos := by
      dsimp only [Q]
      rw [hPos, show 2 * (Real.pi / 2) = Real.pi by ring, Complex.exp_pi_mul_I, neg_one_smul]
    have hQNeg : Q vNeg = -vNeg := by
      dsimp only [Q]
      rw [hNeg, show (-2 : ℝ) * (Real.pi / 2) = -Real.pi by ring, Complex.ofReal_neg,
        neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      simp
    have he' := congrArg Q he
    simp only [map_add, map_smul, map_zero, Q, h₀] at he'
    change M • v₀ + c • Q vPos + c • Q vNeg = 0 at he'
    rw [hQPos, hQNeg, smul_neg, smul_neg] at he'
    have hz : (2 : ℂ) • (M • v₀) = 0 := by
      rw [two_smul]
      calc
        _ = (M • v₀ + c • vPos + c • vNeg) + (M • v₀ + -(c • vPos) + -(c • vNeg)) := by abel
        _ = 0 := by rw [he, he', add_zero]
    have hv₀ : v₀ = 0 := (smul_eq_zero.mp
      ((smul_eq_zero.mp hz).resolve_left (by norm_num))).resolve_left hM
    have hsum : vPos + vNeg = 0 := by
      rw [hv₀, smul_zero, zero_add, ← smul_add] at he
      exact (smul_eq_zero.mp he).resolve_left hc
    change v₀ + vPos + vNeg = 0
    rw [hv₀, zero_add, hsum]
  · intro v
    obtain ⟨v₀, vPos, vNeg, rfl, h₀, hPos, hNeg⟩ := hweights v
    refine ⟨M⁻¹ • v₀ + c⁻¹ • vPos + c⁻¹ • vNeg, ?_⟩
    simp only [map_add, map_smul, hT₀ _ h₀, hT₂ _ 2 (Or.inl rfl) hPos,
      hT₂ _ (-2) (Or.inr rfl) hNeg, smul_smul, inv_mul_cancel₀ hM', inv_mul_cancel₀ hc, one_smul]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- For the exceptional spherical parameters greater than one, the exact
sine-kernel integral is invertible on the compact space with rotation
weights in `{0, 2, -2}`.

Blueprint: unitary_shimura.type_a_rank_one_level_two_kernel
-/
theorem bijective_evenSineKernel_convolution_of_level_two
    {K V : Type*} [Group K] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [CompleteSpace V]
    (μ : Representation ℂ K V) (r : ℝ → K)
    (hweights : ∀ v : V, ∃ v₀ vPos vNeg : V, v = v₀ + vPos + vNeg ∧
      (∀ t : ℝ, μ (r t) v₀ = v₀) ∧
      (∀ t : ℝ, μ (r t) vPos = Complex.exp ((↑(2 * t) : ℂ) * Complex.I) • vPos) ∧
      ∀ t : ℝ, μ (r t) vNeg = Complex.exp ((↑(-2 * t) : ℂ) * Complex.I) • vNeg)
    (n : ℕ) (hn : n ≠ 0) :
    Function.Bijective (fun v : V ↦ ∫ t in (0 : ℝ)..Real.pi,
      (Real.sin t : ℂ) ^ (2 * n) • μ (r t) v) := by
  let w (t : ℝ) : ℂ := (Real.sin t : ℂ) ^ (2 * n)
  let M := ∫ t in (0 : ℝ)..Real.pi, w t
  let c := -((n : ℂ) / ((n : ℂ) + 1)) * M
  have hw : Continuous w := (Complex.continuous_ofReal.comp Real.continuous_sin).pow _
  have hM : M ≠ 0 := by
    have he : M = (↑(∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (2 * n)) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      simp only [M, w, Complex.ofReal_pow]
    rw [he]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (evenSineKernel_mass_pos n))
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (div_ne_zero
    (by exact_mod_cast hn) (by exact_mod_cast Nat.succ_ne_zero n))) hM
  exact bijective_weightedConvolution_of_level_two_coefficients μ r hweights w (hw.intervalIntegrable _ _) c hM hc
    (evenSineKernel_weight_two_integrals n)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Away from the coroot value one, the positive real sine convolution
is bijective on the three spherical level-two rotation weights.

Blueprint: unitary_shimura.type_a_real_sine_moments
-/
theorem bijective_realSineKernel_convolution_of_level_two
    {K V : Type*} [Group K] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [CompleteSpace V]
    (μ : Representation ℂ K V) (r : ℝ → K)
    (hweights : ∀ v : V, ∃ v₀ vPos vNeg : V, v = v₀ + vPos + vNeg ∧
      (∀ t : ℝ, μ (r t) v₀ = v₀) ∧
      (∀ t : ℝ, μ (r t) vPos = Complex.exp ((↑(2 * t) : ℂ) * Complex.I) • vPos) ∧
      ∀ t : ℝ, μ (r t) vNeg = Complex.exp ((↑(-2 * t) : ℂ) * Complex.I) • vNeg)
    {ν : ℝ} (hν : 0 < ν) (hne : ν ≠ 1) :
    Function.Bijective (fun v : V ↦ ∫ t in (0 : ℝ)..Real.pi,
      ((Real.sin t ^ (ν - 1) : ℝ) : ℂ) • μ (r t) v) := by
  let w (t : ℝ) : ℂ := (Real.sin t ^ (ν - 1) : ℝ)
  let M := ∫ t in (0 : ℝ)..Real.pi, w t
  let c := (((1 - ν) / (1 + ν) : ℝ) : ℂ) * M
  have hM : M ≠ 0 := by
    change (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (ν - 1) : ℝ) : ℂ)) ≠ 0
    rw [intervalIntegral.integral_ofReal]
    exact Complex.ofReal_ne_zero.mpr (typeASineMoment_pos (s := ν - 1) (by linarith)).ne'
  have hc : c ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr hne.symm) (by linarith))) hM
  exact bijective_weightedConvolution_of_level_two_coefficients μ r hweights w (intervalIntegrable_realSineKernel hν) c hM hc
    (fun _ hk ↦ realSineKernel_weight_two_integrals hν hk)

end Langlands.RealCoveringGroups

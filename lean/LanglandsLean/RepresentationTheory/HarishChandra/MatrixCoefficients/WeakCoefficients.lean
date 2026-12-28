import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedEstimate

/-! # The weak inequality for an individual tempered coefficient -/

noncomputable section

open MeasureTheory Filter

namespace Langlands.RealCoveringGroups.Iwasawa

variable {N M U ι : Type*} [MeasurableSpace N] [Group M]
  [One U] [MeasurableSpace U] [Fintype ι]

set_option maxHeartbeats 550000 in
/-- A scalar bound for a single coefficient on the Levi gives an
integrable majorant for the rescaled contraction.

Blueprint: unitary_shimura.weak_coefficients
-/
theorem weak_coefficient (du : Measure U) [IsFiniteMeasure du] (μ : Measure N) [SigmaFinite μ]
    (act : U → N → N) (hm : Measurable (fun x : U × N ↦ act x.1 x.2))
    (hp : ∀ u, MeasurePreserving (act u) μ μ) (h1 : ∀ n, act 1 n = n)
    (m : N → M) (J : U → M → ℝ) (Ξ : M → ℝ)
    (hs : ∀ a b, Ξ (b⁻¹ * a) = ∫ u, Real.exp (J u a + J u b) ∂du)
    (H : N → ι → ℝ) (hH : ∀ i, Measurable (fun n ↦ H n i))
    (ρ ν : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (hν : ∀ i, 0 ≤ ν i)
    (R L : N → ℝ) (hR : ∀ u n, ∑ i, ρ i * H (act u n) i = R n + J u (m n))
    (hL : ∀ u n, ∑ i, ν i * H (act u n) i = L n)
    (c : ℝ → N → N)
    (hc : ∀ t : ℝ, 0 ≤ t → ∀ n u i,
      H (act u n) i ≤ H (act u (c t n)) i ∧ H (act u (c t n)) i ≤ 0)
    (hg : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Integrable (fun n ↦ Real.exp (∑ i, (ρ i + δ * ν i) * H n i)) μ)
    (ℓ : M → ℝ) (hℓ : ∀ x, 0 ≤ ℓ x) (hsub : ∀ x y, ℓ (y⁻¹ * x) ≤ ℓ y + ℓ x)
    {B : ℝ} (hB : 0 ≤ B) (hlog : ∀ n, ℓ (m n) ≤ B * (1 - L n))
    (z z' : N → ℂ) (hz : ∀ n, ‖z n‖ = Real.exp (R n + L n))
    (hz' : ∀ n, ‖z' n‖ = Real.exp (R n - L n))
    (f : M → ℂ) {C : ℝ} (hC : 0 ≤ C) (d : ℕ)
    (hweak : ∀ x, ‖f x‖ ≤ C * (1 + ℓ x)^d * Ξ x) :
    ∃ b : N → ℝ, Integrable b μ ∧ ∀ᶠ t in atTop, ∀ᵐ n ∂μ,
      ‖z n * z' (c t n) * f ((m (c t n))⁻¹ * m n)‖ ≤ b n := by
  have hL₀ (n : N) : L n ≤ 0 := by
    rw [← hL 1 n]
    exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hν i)
      ((hc 0 le_rfl n 1 i).1.trans (hc 0 le_rfl n 1 i).2)
  have hL' (n : N) : ∑ i, ν i * H n i = L n := by simpa only [h1] using hL 1 n
  have hLm : Measurable L := by
    rw [← funext hL']
    exact Finset.measurable_fun_sum _ fun i _ ↦ (hH i).const_mul _
  have hi (u n) : L (act u n) = L n := (hL' _).symm.trans (hL _ _)
  let W := fun n ↦ (1 - L n)^d
  have hw₀ : 0 ≤ W := fun n ↦ pow_nonneg (sub_nonneg.mpr ((hL₀ n).trans zero_le_one)) d
  refine tempered_estimate du μ act hm hp h1 m J Ξ hs H hH ρ ν hρ hν R L W hR hL
    (fun u n ↦ by simp only [W, hi]) ((measurable_const.sub hLm).pow_const d)
    hw₀ d (A := 1) zero_le_one (fun n ↦ le_of_eq (one_mul _).symm) c hc hg _
    (C * (1 + 2*B)^d) (by positivity) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine Eventually.of_forall fun n ↦ ?_
  have hmn : L n ≤ L (c t n) := by
    rw [← hL 1 n, ← hL 1 (c t n)]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hc t ht n 1 i).1 (hν i)
  let x := (m (c t n))⁻¹ * m n
  have hx : 1 + ℓ x ≤ (1 + 2*B) * (1 - L n) := by
    have he := (hsub (m n) (m (c t n))).trans (add_le_add (hlog _) (hlog _))
    unfold x
    nlinarith [hL₀ n, mul_le_mul_of_nonneg_left hmn hB]
  have hΞ : 0 ≤ Ξ x := by
    unfold x
    rw [hs]
    exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hfx := (hweak x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg zero_le_one (hℓ x)) hx d) hC) hΞ)
  rw [norm_mul, norm_mul, hz, hz', ← Real.exp_add, ← add_sub_assoc]
  refine (mul_le_mul_of_nonneg_left hfx (Real.exp_pos _).le).trans_eq ?_
  simp only [W, x, mul_pow]
  ring

end Langlands.RealCoveringGroups.Iwasawa

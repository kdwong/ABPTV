import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedDomination

/-! # The weak inequality for Levi coefficients -/

noncomputable section

open MeasureTheory

namespace Langlands.RealCoveringGroups.Iwasawa

variable {N M U ι : Type*}

/-- Absorb polynomial growth in the negative of a real height.

Blueprint: unitary_shimura.levi_estimate
-/
theorem polynomial_weight {L W : N → ℝ} (hL : ∀ n, L n ≤ 0)
    (d : ℕ) {A : ℝ} (hA : 0 ≤ A) (hW : ∀ n, W n ≤ A * (1 - L n)^d)
    (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, ∀ n, W n ≤ C * Real.exp (-(δ * L n)) := by
  refine ⟨A * (Nat.factorial d / δ^d) * Real.exp δ, fun n ↦ (hW n).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA
  have h := Real.pow_div_factorial_le_exp _
    (mul_nonneg hδ.le (sub_nonneg.mpr ((hL n).trans zero_le_one))) d
  rw [mul_pow] at h
  rw [show δ + -(δ * L n) = δ * (1 - L n) by ring, div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos hδ d)).mpr
  rw [mul_comm, mul_comm (Nat.factorial d : ℝ)]
  exact (div_le_iff₀ (by positivity)).mp h

variable [Group M] [MeasurableSpace U] [Fintype ι]

/-- Express a bound by the Harish-Chandra function of the Levi as an
average of products of scalar characters of the minimal parabolic.

Blueprint: unitary_shimura.levi_estimate
-/
theorem levi_estimate (du : Measure U) (act : U → N → N) (m : N → M)
    (J : U → M → ℝ) (Ξ : M → ℝ)
    (hs : ∀ a b, Ξ (b⁻¹ * a) = ∫ u, Real.exp (J u a + J u b) ∂du)
    (H : N → ι → ℝ) (ρ ν : ι → ℝ) (R L W : N → ℝ)
    (hρ : ∀ u n, ∑ i, ρ i * H (act u n) i = R n + J u (m n))
    (hν : ∀ u n, ∑ i, ν i * H (act u n) i = L n)
    (hW : ∀ u n, W (act u n) = W n)
    {z : ℂ} {C : ℝ} {n n' : N}
    (hz : ‖z‖ ≤ C * (W n * Real.exp (R n + L n + R n' - L n') * Ξ ((m n')⁻¹ * m n))) :
    ‖z‖ ≤ C * ∫ u, W (act u n) * Real.exp (∑ i, ((ρ i + ν i) * H (act u n) i +
      (ρ i - ν i) * H (act u n') i)) ∂du := by
  refine hz.trans_eq (congrArg (C * ·) ?_)
  rw [hs, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only [hW, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hρ, hν, mul_assoc, ← Real.exp_add]
  congr 2
  ring

end Langlands.RealCoveringGroups.Iwasawa

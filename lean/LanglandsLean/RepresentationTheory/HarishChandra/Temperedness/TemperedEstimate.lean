import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.LeviEstimate
import LanglandsLean.RepresentationTheory.HarishChandra.Integrals.ScalarConvergence

/-! # An integrable majorant for the leading coefficient -/

noncomputable section

open MeasureTheory Filter

namespace Langlands.RealCoveringGroups.Iwasawa

variable {N M U ι : Type*} [MeasurableSpace N] [Group M]
  [One U] [MeasurableSpace U] [Fintype ι]

set_option maxHeartbeats 700000 in
/-- A weak inequality for the tempered Levi representation, the
Iwasawa identities and scalar convergence suffice for the bound
in the open cell argument.

Blueprint: unitary_shimura.tempered_estimate
-/
theorem tempered_estimate (du : Measure U) [IsFiniteMeasure du] (μ : Measure N) [SigmaFinite μ]
    (act : U → N → N) (hm : Measurable (fun x : U × N ↦ act x.1 x.2))
    (hp : ∀ u, MeasurePreserving (act u) μ μ) (h1 : ∀ n, act 1 n = n)
    (m : N → M) (J : U → M → ℝ) (Ξ : M → ℝ)
    (hs : ∀ a b, Ξ (b⁻¹ * a) = ∫ u, Real.exp (J u a + J u b) ∂du)
    (H : N → ι → ℝ) (hH : ∀ i, Measurable (fun n ↦ H n i))
    (ρ ν : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (hν : ∀ i, 0 ≤ ν i)
    (R L W : N → ℝ) (hR : ∀ u n, ∑ i, ρ i * H (act u n) i = R n + J u (m n))
    (hL : ∀ u n, ∑ i, ν i * H (act u n) i = L n)
    (hw : ∀ u n, W (act u n) = W n) (hW : Measurable W) (hw₀ : 0 ≤ W)
    (d : ℕ) {A : ℝ} (hA : 0 ≤ A) (hWA : ∀ n, W n ≤ A * (1 - L n)^d)
    (c : ℝ → N → N)
    (hc : ∀ t : ℝ, 0 ≤ t → ∀ n u i,
      H (act u n) i ≤ H (act u (c t n)) i ∧ H (act u (c t n)) i ≤ 0)
    (hg : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Integrable (fun n ↦ Real.exp (∑ i, (ρ i + δ * ν i) * H n i)) μ)
    (b : ℝ → N → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᶠ t in atTop, ∀ᵐ n ∂μ, ‖b t n‖ ≤ C * (W n *
      Real.exp (R n + L n + R (c t n) - L (c t n)) * Ξ ((m (c t n))⁻¹ * m n))) :
    ∃ f : N → ℝ, Integrable f μ ∧ ∀ᶠ t in atTop, ∀ᵐ n ∂μ, ‖b t n‖ ≤ f n := by
  have hL₀ (n : N) : L n ≤ 0 := by
    rw [← hL 1 n]
    exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hν i)
      ((hc 0 le_rfl n 1 i).1.trans (hc 0 le_rfl n 1 i).2)
  have hL' (n : N) : ∑ i, ν i * H n i = L n := by simpa only [h1] using hL 1 n
  let D := fun n ↦ ∑ i, ρ i * H n i
  have hD : Measurable D := Finset.measurable_fun_sum _ fun i _ ↦ (hH i).const_mul _
  have hLm : Measurable L := by
    rw [← funext hL']
    exact Finset.measurable_fun_sum _ fun i _ ↦ (hH i).const_mul _
  have he (δ : ℝ) (n : N) : ∑ i, (ρ i + δ * ν i) * H n i = D n + δ * L n := by
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hL', D]
  refine tempered_domination du μ act hm hp H hH ρ ν hρ hν c hc W hW hw₀ ?_ b C hC ?_
  · intro ε hε hε'
    simp_rw [he] at hg ⊢
    exact weighted_integrable hD hLm hW hw₀ hg (polynomial_weight hL₀ d hA hWA) hε hε'
  · filter_upwards [hb] with t ht
    filter_upwards [ht] with n hn
    exact levi_estimate du act m J Ξ hs H ρ ν R L W hR hL hw hn

end Langlands.RealCoveringGroups.Iwasawa

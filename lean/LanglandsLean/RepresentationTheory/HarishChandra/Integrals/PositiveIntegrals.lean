import Mathlib.MeasureTheory.Integral.Prod

/-! # Positive scalar integrals in stages -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Langlands.RealCoveringGroups.Iwasawa

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  {μ ν ξ : Measure G} {F H J : G → ℝ}

omit [MeasurableMul₂ G] in
/-- Rank one change of variables reduces absolute convergence at all
points to the integral at the identity.

Blueprint: unitary_shimura.positive_integrals
-/
theorem positive_step (hi : Integrable F μ)
    (hs : ∀ x, ∃ (T : G → G) (b : ℝ) (d : ℝ≥0∞), AEMeasurable T μ ∧ d ≠ ∞ ∧
      μ.map T = d • μ ∧ (∀ᵐ y ∂μ, F (y*x) = b * F (T y)) ∧ H x = b * d.toReal)
    (x : G) : Integrable (fun y ↦ F (y*x)) μ ∧
      (∫ y, F (y*x) ∂μ) = (∫ y, F y ∂μ) * H x := by
  obtain ⟨T, b, d, ht, hd, hm, he, hx⟩ := hs x
  have hi' : Integrable F (μ.map T) := hm.symm ▸ hi.smul_measure hd
  refine ⟨((hi'.comp_aemeasurable ht).const_mul b).congr (Filter.EventuallyEq.symm he), ?_⟩
  rw [integral_congr_ae he, integral_const_mul, ← integral_map ht hi'.aestronglyMeasurable,
    hm, integral_smul_measure, smul_eq_mul, hx, mul_comm (∫ y, F y ∂μ), mul_assoc]

set_option maxHeartbeats 550000 in
/-- The first integrand is nonnegative, so integrability of its
iterated integral proves absolute convergence of the direct integral.

Blueprint: unitary_shimura.positive_integrals
-/
theorem positive_comp [SFinite μ] [SFinite ν] {a b : ℝ}
    (hF : Measurable F) (hp : 0 ≤ F)
    (h₁ : ∀ x, Integrable (fun y ↦ F (y*x)) μ ∧ (∫ y, F (y*x) ∂μ) = a * H x)
    (h₂ : ∀ x, Integrable (fun y ↦ H (y*x)) ν ∧ (∫ y, H (y*x) ∂ν) = b * J x)
    (hm : (ν.prod μ).map (fun p : G × G ↦ p.2 * p.1) = ξ) (x : G) :
    Integrable (fun y ↦ F (y*x)) ξ ∧ (∫ y, F (y*x) ∂ξ) = (a*b) * J x := by
  let m := fun p : G × G ↦ p.2 * p.1
  have hmeas : Measurable m := measurable_snd.mul measurable_fst
  have hf : Measurable (fun y ↦ F (y*x)) := hF.comp (measurable_mul_const x)
  have hi : Integrable (fun p : G × G ↦ F (m p * x)) (ν.prod μ) := by
    apply (integrable_prod_iff (hf.comp hmeas).aestronglyMeasurable).mpr
    constructor
    · exact Filter.Eventually.of_forall fun y ↦ (h₁ (y*x)).1.congr
        (Filter.Eventually.of_forall fun z ↦ congrArg F (mul_assoc z y x).symm)
    · refine ((h₂ x).1.const_mul a).congr (Filter.Eventually.of_forall fun y ↦ ?_)
      change a * H (y*x) = ∫ z, ‖F (z*y*x)‖ ∂μ
      rw [← (h₁ (y*x)).2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      change F (z * (y*x)) = ‖F (z*y*x)‖
      rw [Real.norm_of_nonneg (hp _), mul_assoc]
  rw [← hm]
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable hmeas.aemeasurable).mpr hi, ?_⟩
  rw [integral_map hmeas.aemeasurable hf.aestronglyMeasurable, integral_prod _ hi,
    mul_assoc, ← (h₂ x).2, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  change (∫ z, F (z*y*x) ∂μ) = a * H (y*x)
  simp_rw [mul_assoc, (h₁ (y*x)).2]

/-- Convergence and the scalar product formula for arbitrary length.

Blueprint: unitary_shimura.positive_integrals
-/
theorem positive_string [MeasurableSingletonClass G]
    (f : ℕ → G → ℝ) (α β : ℕ → Measure G) [∀ i, SFinite (α i)] [∀ i, SFinite (β i)]
    (c : ℕ → ℝ) (n : ℕ) (h₀ : α 0 = Measure.dirac 1)
    (hf : Measurable (f 0)) (hp : 0 ≤ f 0)
    (h : ∀ i < n, ∀ x, Integrable (fun y ↦ f i (y*x)) (β i) ∧
      (∫ y, f i (y*x) ∂β i) = c i * f (i+1) x)
    (hm : ∀ i < n, ((β i).prod (α i)).map (fun p : G × G ↦ p.2 * p.1) = α (i+1)) (x : G) :
    Integrable (fun y ↦ f 0 (y*x)) (α n) ∧
      (∫ y, f 0 (y*x) ∂α n) = (∏ j ∈ Finset.range n, c j) * f n x := by
  induction n generalizing x with
  | zero =>
    rw [h₀, integral_dirac, one_mul, Finset.prod_range_zero, one_mul]
    exact ⟨integrable_dirac (by simp), rfl⟩
  | succ n ih =>
    rw [Finset.prod_range_succ]
    exact positive_comp hf hp (ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hm i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))
      (hm n (Nat.lt_succ_self n)) x

end Langlands.RealCoveringGroups.Iwasawa

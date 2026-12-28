import LanglandsLean.RepresentationTheory.HarishChandra.Integrals.RankOneDecay
import LanglandsLean.RepresentationTheory.HarishChandra.Integrals.PositiveIntegrals

/-! # Absolute convergence of the scalar majorant -/

noncomputable section

open MeasureTheory Module
open scoped ENNReal

namespace Langlands.RealCoveringGroups.Iwasawa

variable {G N : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableSingletonClass G] [MeasurableSpace N] {μ : Measure N}

set_option maxHeartbeats 750000 in
/-- Absolute convergence for the opposite nilradical from positive
rank one parameters, the coordinate formulas, and measure identities.

Blueprint: unitary_shimura.scalar_convergence
-/
theorem rank_one_string (ι : N → G) (hi : AEMeasurable ι μ)
    (f : ℕ → G → ℝ) (α β : ℕ → Measure G) [∀ i, SFinite (α i)] [∀ i, SFinite (β i)]
    (n : ℕ) (h₀ : α 0 = Measure.dirac 1) (hn : α n = μ.map ι)
    (hf : ∀ i, Measurable (f i)) (hp : 0 ≤ f 0)
    (hm : ∀ i < n, ((β i).prod (α i)).map (fun p : G × G ↦ p.2 * p.1) = α (i+1))
    (E F : ℕ → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    (dx : ∀ i, Measure (E i)) (dy : ∀ i, Measure (F i))
    [∀ i, (dx i).IsAddHaarMeasure] [∀ i, (dy i).IsAddHaarMeasure]
    (u : ∀ i, E i × F i → G) (hu : ∀ i < n, Measurable (u i))
    (hβ : ∀ i < n, β i = ((dx i).prod (dy i)).map (u i))
    (t : ℕ → ℝ) (ht : ∀ i < n, 0 < t i)
    (he : ∀ i < n, ∀ p, f i (u i p) =
      ((1 + ‖p.1‖ ^ 2) ^ 2 + ‖p.2‖ ^ 2) ^
        (-(((finrank ℝ (E i) : ℝ) + 2 * finrank ℝ (F i)) / 4 + t i / 2)))
    (hs : ∀ i < n, ∀ x, ∃ (T : G → G) (b : ℝ) (d : ℝ≥0∞), AEMeasurable T (β i) ∧ d ≠ ∞ ∧
      (β i).map T = d • β i ∧ (∀ᵐ y ∂β i, f i (y*x) = b * f i (T y)) ∧
      f (i+1) x = b * d.toReal) :
    Integrable (fun y ↦ f 0 (ι y)) μ := by
  have hg (i : ℕ) (h : i < n) : Integrable (f i) (β i) := by
    rw [hβ i h]
    apply (integrable_map_measure (hf i).aestronglyMeasurable (hu i h).aemeasurable).mpr
    exact (rank_one_parameter (dx i) (dy i) (ht i h)).congr
      (Filter.Eventually.of_forall fun p ↦ (he i h p).symm)
  have h := (positive_string f α β (fun i ↦ ∫ y, f i y ∂β i) n h₀ (hf 0) hp
    (fun i h ↦ positive_step (hg i h) (hs i h)) hm 1).1
  rw [hn] at h
  simpa only [Function.comp_def, mul_one] using h.comp_aemeasurable hi

/-- A subexponential weight can be absorbed by half of the strictly
positive exponent.

Blueprint: unitary_shimura.scalar_convergence
-/
theorem weighted_integrable {D L W : N → ℝ}
    (hD : Measurable D) (hL : Measurable L) (hW : Measurable W) (hw : 0 ≤ W)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Integrable (fun n ↦ Real.exp (D n + δ * L n)) μ)
    (hb : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n, W n ≤ C * Real.exp (-(δ * L n)))
    {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1) :
    Integrable (fun n ↦ W n * Real.exp (D n + ε * L n)) μ := by
  obtain ⟨C, hC⟩ := hb (ε/2) (half_pos hε)
  refine ((h (ε/2) (half_pos hε) (by linarith)).const_mul C).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hw n) (Real.exp_pos _).le)]
  refine (mul_le_mul_of_nonneg_right (hC n) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add, show -(ε/2 * L n) + (D n + ε * L n) =
    D n + ε/2 * L n by ring]

end Langlands.RealCoveringGroups.Iwasawa

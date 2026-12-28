import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.OpenCellTranslation
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

/-! # Nonvanishing on finite vectors by compact localization -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Langlands.RealCoveringGroups.OpenCellFormula

variable {X N : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace N] [MeasurableSpace N] [OpensMeasurableSpace N] [One N]
  {μ : Measure N} [Measure.IsOpenPosMeasure μ]
  (κ : N → X) (hκ : Topology.IsOpenEmbedding κ)
  (A : Subalgebra ℝ C(X, ℝ)) (hs : A.SeparatesPoints)

include hκ hs

set_option maxHeartbeats 650000 in
/-- A separating algebra of real multipliers detects every continuous
integrable scalar coefficient nonzero at the distinguished point.

Blueprint: unitary_shimura.compact_localization
-/
theorem nonzero_multiplier (b : N → ℂ) (hb : Continuous b) (hi : Integrable b μ)
    (hn : b 1 ≠ 0) : ∃ u : A, (∫ n, (u.val (κ n) : ℂ) * b n ∂μ) ≠ 0 := by
  let B := fun (u : C(X, ℝ)) (n : N) ↦ (u (κ n) : ℂ) * b n
  have hB (u : C(X, ℝ)) : Continuous (B u) :=
    (Complex.continuous_ofReal.comp (u.continuous.comp hκ.continuous)).mul hb
  have hbound (u : C(X, ℝ)) (n : N) : ‖B u n‖ ≤ ‖u‖ * ‖b n‖ := by
    dsimp only [B]
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (u.norm_coe_le_norm _) (norm_nonneg _)
  have hI (u : C(X, ℝ)) : Integrable (B u) μ :=
    (hi.norm.const_mul ‖u‖).mono' (hB u).aestronglyMeasurable
      (Eventually.of_forall (hbound u))
  let J := fun (u : C(X, ℝ)) ↦ ∫ n, B u n ∂μ
  have hJ : Continuous J := by
    refine continuous_iff_continuousAt.mpr fun u ↦ ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun n ↦ (‖u‖ + 1) * ‖b n‖)
      (Eventually.of_forall fun w ↦ (hI w).aestronglyMeasurable) ?_
      (hi.norm.const_mul _) (Eventually.of_forall fun n ↦ ?_)
    · have hh : ∀ᶠ w in 𝓝 u, ‖w‖ < ‖u‖ + 1 :=
        (continuous_norm.tendsto u).eventually (gt_mem_nhds (lt_add_one _))
      exact hh.mono fun w hw ↦ Eventually.of_forall fun n ↦ (hbound w n).trans
        (mul_le_mul_of_nonneg_right hw.le (norm_nonneg _))
    · exact (Complex.continuous_ofReal.comp (continuous_eval_const (κ n))).continuousAt
        |>.tendsto.mul tendsto_const_nhds
  by_contra! hz
  have hz' (u : C(X, ℝ)) : J u = 0 :=
    closure_minimal (s := (A : Set C(X, ℝ))) (t := {w | J w = 0})
      (fun w hw ↦ hz ⟨w, hw⟩) (isClosed_eq hJ continuous_const)
      (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A hs u)
  let S := {n | 0 < (b n / b 1).re}
  have ho : IsOpen (κ '' S) :=
    hκ.isOpenMap _ (isOpen_lt continuous_const (Complex.continuous_re.comp (hb.div_const _)))
  have h₁ : 1 ∈ S := by simp [S, div_self hn]
  have hd : Disjoint (κ '' S)ᶜ {κ 1} := by
    rw [Set.disjoint_singleton_right]
    exact fun hx ↦ hx ⟨1, h₁, rfl⟩
  obtain ⟨u, hu, hu', hpos⟩ := exists_continuous_zero_one_of_isClosed
    ho.isClosed_compl isClosed_singleton hd
  let f := fun n ↦ B u n / b 1
  have hf : Integrable f μ := (hI u).div_const _
  have hp (n : N) : 0 ≤ (f n).re := by
    change 0 ≤ ((u (κ n) : ℂ) * b n / b 1).re
    rw [mul_div_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    by_cases h : n ∈ S
    · exact mul_nonneg (hpos _).1 (le_of_lt h)
    have he : u (κ n) = 0 := hu (show κ n ∈ (κ '' S)ᶜ from
      fun ⟨x, hx, he⟩ ↦ h (hκ.injective he ▸ hx))
    rw [he, zero_mul]
  have he : f 1 = 1 := by
    change (u (κ 1) : ℂ) * b 1 / b 1 = 1
    rw [show u (κ 1) = 1 from hu' (Set.mem_singleton _), Complex.ofReal_one, one_mul,
      div_self hn]
  have hgt : 0 < ∫ n, (f n).re ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero
      (Complex.continuous_re.comp ((hB u).div_const _)) hf.re hp
      (show (f 1).re ≠ 0 by rw [he, Complex.one_re]; exact one_ne_zero)
  have hzero : (∫ n, f n ∂μ) = 0 := by
    change (∫ n, B u n / b 1 ∂μ) = 0
    rw [integral_div, show (∫ n, B u n ∂μ) = 0 from hz' u, zero_div]
  have eq : (∫ n, (f n).re ∂μ) = (∫ n, f n ∂μ).re := integral_re hf
  rw [eq, hzero, Complex.zero_re] at hgt
  exact lt_irrefl _ hgt

/-- Scalar nonvanishing follows from stability under the compact
multipliers of a single pair of sections.

Blueprint: unitary_shimura.compact_localization
-/
theorem nonzero_of_multipliers {V F : Type*} (B : V → F → N → N → ℂ)
    (v : V) (f : F) (hc : Continuous (fun n ↦ B v f n 1))
    (hi : Integrable (fun n ↦ B v f n 1) μ) (h₁ : B v f 1 1 ≠ 0)
    (ha : ∀ u : A, ∃ w, ∀ n, B w f n 1 = (u.val (κ n) : ℂ) * B v f n 1) :
    ∃ w g, (∫ n, B w g n 1 ∂μ) ≠ 0 := by
  obtain ⟨u, hu⟩ := nonzero_multiplier κ hκ A hs _ hc hi h₁
  obtain ⟨w, hw⟩ := ha u
  refine ⟨w, f, ?_⟩
  simp_rw [hw]
  exact hu

end Langlands.RealCoveringGroups.OpenCellFormula

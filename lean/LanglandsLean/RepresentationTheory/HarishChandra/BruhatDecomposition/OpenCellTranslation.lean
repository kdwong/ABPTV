import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.OpenCellFormula
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Translation on induced sections and the weak integral -/

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Langlands.RealCoveringGroups.OpenCellFormula

variable {N V F : Type*} [MeasurableSpace N] [TopologicalSpace N] [One N]
  {μ : Measure N} {B : V → F → N → N → ℂ}

/-- A nonzero compactly supported test on the open cell suffices when
the functional is continuous on a realization with dense finite vectors.

Blueprint: unitary_shimura.open_cell_translation
-/
theorem nonzero_of_dense [Measure.IsOpenPosMeasure μ] {U : Type*} [TopologicalSpace U]
    (f : F) (ι : V → U) (hi : DenseRange ι) (J : U → N → ℂ)
    (he : ∀ v, ∀ᵐ n ∂μ, J (ι v) n = B v f n 1)
    (hc : Continuous (fun u ↦ ∫ n, J u n ∂μ))
    (u : U) (b : ℂ) (hb : b ≠ 0) (φ : N → ℝ) (hφ : Continuous φ)
    (hp : 0 ≤ φ) (hn : 0 < φ 1) (ha : Integrable φ μ)
    (hu : ∀ᵐ n ∂μ, J u n = b * φ n) :
    ∃ v, (∫ n, B v f n 1 ∂μ) ≠ 0 := by
  by_contra! hz
  have h0 : (fun y ↦ ∫ n, J y n ∂μ) = fun _ ↦ 0 :=
    hi.equalizer hc continuous_const (funext fun v ↦ (integral_congr_ae (he v)).trans (hz v))
  have hx : (∫ n, J u n ∂μ) = 0 := congrFun h0 u
  rw [integral_congr_ae hu, integral_const_mul, integral_complex_ofReal] at hx
  exact (mul_ne_zero hb (Complex.ofReal_ne_zero.mpr
    (integral_pos_of_integrable_nonneg_nonzero hφ ha hp hn.ne').ne')) hx

variable [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
  {m : V →ₗ[ℂ] F →ₗ[ℂ] ℝ → ℂ} {s : ℝ → ℂ} {c : ℝ → N → N}

/-- The scalar weak integral is absolutely convergent.

Blueprint: unitary_shimura.open_cell_translation
-/
theorem integrable (h : OpenCellFormula m s μ c B) (v : V) (f : F) :
    Integrable (fun n ↦ B v f n 1) μ := by
  obtain ⟨b, hi, hb⟩ := h.bound v f
  have ht : Tendsto (fun j : ℕ ↦ (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨k, hk⟩ := eventually_atTop.mp (ht.eventually ((h.measurable v f).and hb))
  let a := fun j : ℕ ↦ ((j + k : ℕ) : ℝ)
  have ha : Tendsto a atTop atTop := ht.comp (tendsto_add_atTop_nat k)
  let L := fun (j : ℕ) n ↦ B v f n (c (a j) n)
  have hm (j : ℕ) : AEStronglyMeasurable (L j) μ := (hk (j + k) (Nat.le_add_left k j)).1
  have hl (n : N) : Tendsto (fun j ↦ L j n) atTop (𝓝 (B v f n 1)) :=
    (h.continuous v f n).tendsto.comp ((h.contract n).comp ha)
  have hd : ∀ᵐ n ∂μ, ∀ j, ‖L j n‖ ≤ b n :=
    ae_all_iff.mpr fun j ↦ (hk (j + k) (Nat.le_add_left k j)).2
  exact hi.mono' (aestronglyMeasurable_of_tendsto_ae _ hm (Eventually.of_forall hl))
    (hd.mono fun n hn ↦ le_of_tendsto (hl n).norm (Eventually.of_forall hn))

set_option maxHeartbeats 500000 in
/-- Right translation and the covariance of the initial parabolic give
the exponent ν − ρ in the leading term. Here z = ν(H) and r = ρ(H).

Blueprint: unitary_shimura.open_cell_translation
-/
theorem of_translation {G S : Type*} [Group G] [AddCommGroup S] [Module ℂ S]
    (ι : N → G) (a : ℝ → G) (z : ℂ) (r : ℝ)
    (Φ : V → G → S) (Ψ : F → G → Module.Dual ℂ S)
    (ha : ∀ t n, ι (c t n) * a t = a t * ι n)
    (hc : ∀ n, Tendsto (fun t ↦ c t n) atTop (𝓝 1))
    (hc' : ∀ t, AEMeasurable (c t) μ)
    (hμ : ∀ t, μ.map (c t) = ENNReal.ofReal (Real.exp (2 * r * t)) • μ)
    (hΦ : ∀ v t n, Φ v (a t * ι n) = Complex.exp ((z + r) * t) • Φ v (ι n))
    (hm : ∀ v f t, m v f t = ∫ n, Ψ f (ι n) (Φ v (ι n * a t)) ∂μ)
    (ht : ∀ v f t, Measurable (fun n ↦ Ψ f (ι n) (Φ v (ι n * a t))))
    (hB : ∀ v f n u, B v f n u = Ψ f (ι u) (Φ v (ι n)))
    (hu : ∀ v f n, ContinuousAt (B v f n) 1)
    (hn : ∀ v f, ∀ᶠ t in atTop, AEStronglyMeasurable (fun n ↦ B v f n (c t n)) μ)
    (hb : ∀ v f, ∃ b : N → ℝ, Integrable b μ ∧
      ∀ᶠ t in atTop, ∀ᵐ n ∂μ, ‖B v f n (c t n)‖ ≤ b n) :
    OpenCellFormula m (fun t ↦ Complex.exp (((r : ℂ) - z) * t)) μ c B := by
  refine ⟨hc, hu, hn, hb, fun v f t ↦ ?_⟩
  rw [hm v f t]
  refine openCell_rescale μ (c t) (B v f) (Complex.exp ((z + r) * t)) _ _ (hc' t)
    (hμ t) _ (ht v f t).aestronglyMeasurable ?_ (Complex.exp_ne_zero _) ?_
  · intro n
    rw [ha, hΦ, map_smul, smul_eq_mul, hB]
  · rw [← Complex.exp_add, ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.ofReal_exp]
    push_cast
    congr 1
    ring

end Langlands.RealCoveringGroups.OpenCellFormula

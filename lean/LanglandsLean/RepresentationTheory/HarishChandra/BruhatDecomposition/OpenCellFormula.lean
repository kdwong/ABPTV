import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.AnalyticCoefficients
import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.OpenCellLimit

/-! # Weak integration of open cell coefficients -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Langlands.RealCoveringGroups

variable {V F E N : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup E] [Module ℂ E] [MeasurableSpace N] [TopologicalSpace N] [One N]
  {m : V →ₗ[ℂ] F →ₗ[ℂ] ℝ → ℂ} {s : ℝ → ℂ} {μ : Measure N}
  {c : ℝ → N → N} {B : V → F → N → N → ℂ}

/-- For each pair of vectors the rescaled coefficient is the integral of
the pairing at n and its contract, with an integrable majorant for large t.

Blueprint: unitary_shimura.open_cell_formula
-/
structure OpenCellFormula (m : V →ₗ[ℂ] F →ₗ[ℂ] ℝ → ℂ) (s : ℝ → ℂ)
    (μ : Measure N) (c : ℝ → N → N) (B : V → F → N → N → ℂ) : Prop where
  contract : ∀ n, Tendsto (fun t ↦ c t n) atTop (𝓝 1)
  continuous : ∀ v f n, ContinuousAt (B v f n) 1
  measurable : ∀ v f, ∀ᶠ t in atTop, AEStronglyMeasurable (fun n ↦ B v f n (c t n)) μ
  bound : ∀ v f, ∃ b : N → ℝ, Integrable b μ ∧
    ∀ᶠ t in atTop, ∀ᵐ n ∂μ, ‖B v f n (c t n)‖ ≤ b n
  formula : ∀ v f t, s t * m v f t = ∫ n, B v f n (c t n) ∂μ

namespace OpenCellFormula

/-- The limit pairs the integral of the first vector with the evaluation
of the second one at the identity.

Blueprint: unitary_shimura.open_cell_formula
-/
theorem leading (h : OpenCellFormula m s μ c B) (v : V) (f : F) :
    Tendsto (fun t ↦ s t * m v f t) atTop (𝓝 (∫ n, B v f n 1 ∂μ)) := by
  obtain ⟨b, hi, hb⟩ := h.bound v f
  exact openCell_limit μ c h.contract _ (h.continuous v f) (h.measurable v f)
    b hi hb s _ (h.formula v f)

omit [TopologicalSpace N] [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F] in
/-- Nonvanishing follows by approximation of a test function with
nonzero integral, for a single fixed functional.

Blueprint: unitary_shimura.open_cell_formula
-/
theorem nonzero_of_approximation (f : F) (v : ℕ → V) (φ : N → ℂ)
    (hφ : (∫ n, φ n ∂μ) ≠ 0)
    (hm : ∀ j, AEStronglyMeasurable (fun n ↦ B (v j) f n 1) μ)
    (b : N → ℝ) (hb : Integrable b μ) (hd : ∀ j, ∀ᵐ n ∂μ, ‖B (v j) f n 1‖ ≤ b n)
    (hc : ∀ᵐ n ∂μ, Tendsto (fun j ↦ B (v j) f n 1) atTop (𝓝 (φ n))) :
    ∃ x, (∫ n, B x f n 1 ∂μ) ≠ 0 := by
  by_contra! hz
  have hl := tendsto_integral_of_dominated_convergence b hm hb hd hc
  simp only [hz] at hl
  exact hφ (tendsto_nhds_unique hl tendsto_const_nhds)

end OpenCellFormula

/-- A pointwise limit of the rescaled coefficients represented by
vectors of E determines a linear map into E.

Blueprint: unitary_shimura.open_cell_formula
-/
theorem IsAnalyticCoefficient.linear_of_limit (e : F →ₗ[ℂ] Module.Dual ℂ E)
    (he : ∀ {x y : E}, (∀ f, e f x = e f y) → x = y)
    (β : V → E) (hl : ∀ v f, Tendsto (fun t ↦ s t * m v f t) atTop (𝓝 (e f (β v)))) :
    (∀ v w, β (v + w) = β v + β w) ∧ ∀ (z : ℂ) v, β (z • v) = z • β v := by
  constructor
  · intro v w
    refine he fun f ↦ ?_
    rw [map_add]
    apply tendsto_nhds_unique (hl (v + w) f)
    simpa only [map_add, LinearMap.add_apply, Pi.add_apply, mul_add] using
      (hl v f).add (hl w f)
  · intro z v
    refine he fun f ↦ ?_
    rw [map_smul, smul_eq_mul]
    apply tendsto_nhds_unique (hl (z • v) f)
    refine ((hl v f).const_mul z).congr' (Eventually.of_forall fun t ↦ ?_)
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.FiniteNonvanishing

/-! # The weak leading term from parabolic sections -/

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.OpenCellFormula

open HarishChandra HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G K H V F E S X R N l : Type*} [Group G] [Group K] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup E] [Module ℂ E] [Nontrivial E] [AddCommGroup S] [Module ℂ S]
  [TopologicalSpace R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace N] [MeasurableSpace N] [OpensMeasurableSpace N] [Group N]
  [LieRing l] [LieAlgebra ℂ l]
  {M : HarishChandraPair H l} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  {D : ComplexAffineGroup K} {i : H →* K} {τ : Representation ℂ H E} {π : Representation ℂ K V}
  {m : V →ₗ[ℂ] F →ₗ[ℂ] ℝ → ℂ} {μ : Measure N} [Measure.IsOpenPosMeasure μ] {c : ℝ → N → N}

set_option maxHeartbeats 750000 in
/-- The parabolic section identities, compact realization and domination
yield the open cell formula and nonvanishing without a prescribed test vector.

Blueprint: unitary_shimura.section_coefficients
-/
theorem of_sections (hτ : IsGKModule M τ d)
    (hπ : D.IsRational π) (q : IntertwiningMap (π.comp i) τ) (hq : Function.Surjective q)
    (hv : ∀ f, IsCompactSection D i τ f → ∃ v, ∀ k, q (π k v) = f k)
    (e : F → (finitePart τ.dual).toSubmodule) (he : Function.Surjective e)
    (a : R → K) (p : C(R, X)) (κ : N → X) (hκ : Topology.IsOpenEmbedding κ)
    (hs : (compactMultipliers D i a p).SeparatesPoints)
    (ι : N →* G) (A : ℝ → G) (z : ℂ) (r : ℝ)
    (Φ : V → G → S) (Ψ : F → G → Module.Dual ℂ S)
    (h₁ : ∀ v f, Ψ f 1 (Φ v 1) = (e f).val (q v))
    (h₀ : ∀ f, e f = 0 → Ψ f 1 = 0)
    (hv' : ∀ n, ∃ (k : R) (L : E →ₗ[ℂ] S), p k = κ n ∧
      ∀ v, Φ v (ι n) = L (q (π (a k) v)))
    (ha : ∀ t n, ι (c t n) * A t = A t * ι n)
    (hc : ∀ n, Tendsto (fun t ↦ c t n) atTop (𝓝 1))
    (hc' : ∀ t, AEMeasurable (c t) μ)
    (hμ : ∀ t, μ.map (c t) = ENNReal.ofReal (Real.exp (2 * r * t)) • μ)
    (hΦ : ∀ v t n, Φ v (A t * ι n) = Complex.exp ((z + r) * t) • Φ v (ι n))
    (hm : ∀ v f t, m v f t = ∫ n, Ψ f (ι n) (Φ v (ι n * A t)) ∂μ)
    (ht : ∀ v f t, Measurable (fun n ↦ Ψ f (ι n) (Φ v (ι n * A t))))
    (hu : ∀ v f n, ContinuousAt (fun w ↦ Ψ f (ι w) (Φ v (ι n))) 1)
    (hψ : ∀ v f, Continuous (fun n ↦ Ψ f 1 (Φ v (ι n))))
    (hn : ∀ v f, ∀ᶠ t in atTop, AEStronglyMeasurable (fun n ↦ Ψ f (ι (c t n)) (Φ v (ι n))) μ)
    (hb : ∀ v f, ∃ b : N → ℝ, Integrable b μ ∧
      ∀ᶠ t in atTop, ∀ᵐ n ∂μ, ‖Ψ f (ι (c t n)) (Φ v (ι n))‖ ≤ b n) :
    let B := fun v f n u ↦ Ψ f (ι u) (Φ v (ι n))
    OpenCellFormula m (fun t ↦ Complex.exp (((r : ℂ) - z) * t)) μ c B ∧
    (∀ f, e f = 0 → ∀ v, ∀ᵐ n ∂μ, B v f n 1 = 0) ∧
    ∃ v f, (∫ n, B v f n 1 ∂μ) ≠ 0 := by
  let B := fun v f n u ↦ Ψ f (ι u) (Φ v (ι n))
  have ho : OpenCellFormula m (fun t ↦ Complex.exp (((r : ℂ) - z) * t)) μ c B :=
    of_translation ι A z r Φ Ψ ha hc hc' hμ hΦ hm ht (fun _ _ _ _ ↦ rfl) hu hn hb
  refine ⟨ho, ?_, nonzero_on_sections hτ hπ q hq hv e he a p κ hκ hs B ?_ ?_ ?_ ho.integrable⟩
  · intro f hf v
    exact Eventually.of_forall fun n ↦ by simp only [map_one, h₀ f hf, LinearMap.zero_apply]
  · intro v f
    simpa only [B, map_one] using h₁ v f
  · intro n f
    obtain ⟨k, L, hk, hv⟩ := hv' n
    exact ⟨k, (Ψ f (ι 1)).comp L, hk, fun v ↦ congrArg (Ψ f (ι 1)) (hv v)⟩
  · intro v f
    simpa only [B, map_one] using hψ v f

end Langlands.RealCoveringGroups.OpenCellFormula

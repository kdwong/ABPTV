import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.GraphFrame
import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.GraphGrowth
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactAccretive
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactApproximation
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.AverageTranspose

/-! # A regular realization of the grading and opposite derivatives -/

open MeasureTheory

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {R J : Type*} [CommRing R] [Algebra ℂ R] [Fintype J]

open Filter Set Topology

variable {L : Type*} [TopologicalSpace L]

variable [DecidableEq J] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {r : R →ₐ[ℂ] C(L,ℂ)} {e : L} {D : J → Derivation ℂ R R}
  {F : V →ₗ[ℂ] R} {A : End ℂ V} {B : J → End ℂ V} {α : J → ℝ}

/-- A realization by real differentiation in the grading direction and by
a transverse family of derivatives at the identity.

Blueprint: harish_chandra.regular_frame
-/
structure RegularFrame (r : R →ₐ[ℂ] C(L,ℂ)) (e : L) (D : J → Derivation ℂ R R)
    (F : V →ₗ[ℂ] R) (A : End ℂ V) (B : J → End ℂ V) : Prop where
  grading : ∃ (b : R) (c : J → R), (∀ k, 0 ≤ (r b k).re) ∧
    (∀ k j, (r (c j) k).im = 0) ∧ ∀ v, F (A v) = regularOperator b (regularField D c) (F v)
  transverse : ∃ (b : J → R) (c : Matrix J J R), r c.det e ≠ 0 ∧
    ∀ i v, F (B i v) = regularOperator (b i) (regularField D (c i)) (F v)

variable [CompactSpace L] [T2Space L] [MeasurableSpace L] [BorelSpace L]

set_option maxHeartbeats 900000 in
/-- The maximum principle, growth and approximation inequalities follow
from a regular frame.

Blueprint: harish_chandra.frame_estimates
-/
theorem RegularFrame.estimates (h : RegularFrame r e D F A B)
    (h₀ : Algebra.FiniteType ℂ R) (hc : ∀ f, ∃ g, r g = star (r f))
    (hs : ∀ a b : L, a ≠ b → ∃ f, r f a ≠ r f b)
    (hd : CompactDirections r e D)
    (μ : Measure L) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {p : Seminorm ℂ R} (hp : ∀ f, p f = ‖r f‖)
    {m : Dual ℂ R} (hm : ∀ f, m f = ∫ k, r f k ∂μ)
    (hB : ∀ i v, B i (A v) = A (B i v) + (α i : ℂ) • B i v) :
    (∀ t : ℝ, 0 ≤ t → ∀ v, p (F v) ≤ p (F (v + (t : ℂ) • A v))) ∧
    (∃ a : ℝ, 0 < a ∧ ∀ v, Tendsto (fun n : ℕ ↦ (a / ((n+1 : ℕ) : ℝ))^(n+1) *
      graphSeminorm (p.comp F) B ((A^(n+1)) v)) atTop (𝓝 0)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ f : R, ∀ v, ‖r (F v) e - coefficientAverage m F f v‖ ≤
      ε * graphSeminorm (p.comp F) B v := by
  obtain ⟨b,c,hb,hc',ha⟩ := h.grading
  refine ⟨?_,?_,?_⟩
  · intro t ht v
    rw [hp,hp,map_add,map_smul,ha]
    exact hd.accretive hb hc' t ht _
  · have h₁ : p 1 ≤ 1 := by
      rw [hp,map_one]
      exact (ContinuousMap.norm_le _ zero_le_one).mpr (by simp)
    have h₂ (x y : R) : p (x*y) ≤ p x * p y := by rw [hp,hp,hp,map_mul]; exact norm_mul_le _ _
    exact graph_growth h₀ h₁ h₂ (regularOperator_leibniz _ _) ha hB
  intro ε he
  let P := graphSeminorm (p.comp F) B
  have h₁ (x k) : ‖r x k‖ ≤ p x := by rw [hp]; exact (r _).norm_coe_le_norm _
  have h₂ (v k) : ‖r (F v) k‖ ≤ P v := (h₁ _ k).trans (graph_majorant (p.comp F) B v)
  obtain ⟨u,z,hz,h₃⟩ := h.transverse
  obtain ⟨f,hf⟩ := compact_approximation μ r hc hs e (fun v ↦ r (F v)) P h₂
    (graph_oscillation h₃ hz P h₂ (fun i v k ↦ (h₁ _ k).trans
      (graph_derivative (p.comp F) B i v)) hd) ε he
  refine ⟨f,fun v ↦ ?_⟩
  change ‖r (F v) e - m (f * F v)‖ ≤ _
  rw [hm,map_mul]
  exact hf v

end Langlands.HarishChandra.Jacquet

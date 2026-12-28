import LanglandsLean.RepresentationTheory.HarishChandra.Jets.UniformJetOrder
import LanglandsLean.RepresentationTheory.HarishChandra.Families.AffineSectionsLie
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CountableSpan
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.ParameterDenominator

/-! # Specialization of powers of a graded nilradical -/

noncomputable section

open Module Polynomial Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V u : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  {σ : ℂ → u →ₗ⁅ℂ⁆ End ℂ V} {A : ℂ → End ℂ V}
  {R : Set u} {S : Finset ℝ}

local notation "PV" => PolynomialModule ℂ V
local notation "ev" => PolynomialModule.eval (R := ℂ) (M := V)

set_option maxHeartbeats 1350000 in
/-- A sufficiently high power on uncountably many fibres detects any prescribed
power at the origin, even if the dimensions of ordinary coinvariants jump.

Blueprint: harish_chandra.power_specialization
-/
theorem power_specialization
    (hg : IsFinitelyGeneratedLieAction (σ 0))
    (hσ : ∀ Y z, σ z Y = σ 0 Y + z • (σ 1 Y - σ 0 Y))
    (hA : ∀ z, A z = A 0 + z • (A 1 - A 0))
    (hr : Submodule.span ℂ R = ⊤)
    (h : ∀ Y ∈ R, ∃ t ∈ S, ∀ z v, A z (σ z Y v) - σ z Y (A z v) = (t : ℂ) • σ z Y v)
    {ε : ℝ} (hS : ∀ t ∈ S, ε ≤ t) (he : 0 < ε) (j : ℕ) :
    ∃ d : ℕ, ∀ (f : PV) (D : Set ℂ), ¬D.Countable →
      (∀ z ∈ D, ev z f ∈ power (Set.range (σ z)) d) → ev 0 f ∈ power (Set.range (σ 0)) j := by
  obtain ⟨δ,hδ⟩ := affine_action hσ
  let B := affineLift A
  have hb (z f) : ev z (B f) = A z (ev z f) := eval_affineLift hA z f
  have hc (Y w) : parameter V (δ Y w) = δ Y (parameter V w) :=
    commutes_parameter (A := fun z ↦ σ z Y) (hδ Y) w
  have he₀ (w) : ev 0 w = 0 ↔ ∃ y, parameter V y = w := by
    simpa only [zero_smul,sub_zero] using eval_kernel 0 w
  have hB : ∀ Y ∈ R, ∃ t ∈ S, ∀ f, B (δ Y f) - δ Y (B f) = (t : ℂ) • δ Y f := by
    intro Y hY
    obtain ⟨t,ht,ht'⟩ := h Y hY
    exact ⟨t,ht,affine_grading (X := fun z ↦ σ z Y) (hδ Y) hb ht'⟩
  obtain ⟨d,hd⟩ := uniform_jet_order hg hr hB hS he parameter_injective hc (commutes_parameter hb)
    (ev 0) (eval_onto 0) he₀ (fun Y ↦ hδ Y 0) (hb 0) j
  refine ⟨d,fun f D hD hf ↦ ?_⟩
  let L := power (Set.range δ) d
  have hL : L ≤ L.comap (parameter V) :=
    Submodule.map_le_iff_le_comap.mp (map_power_range_le (X := δ) (Y := δ) hc d)
  obtain ⟨s,hs,hs'⟩ := countable_span hg
  obtain ⟨F,hF,hF'⟩ := polynomial_countable hs hs'
  have hdiv (z) (hz : z ∈ D) : ∃ w, f - (parameter V w - z • w) ∈ L := by
    have hq := map_power_eq (X := δ) (Y := σ z) (f := ev z) (fun Y ↦ hδ Y z) (eval_onto z) d
    obtain ⟨y,hy,hy'⟩ := (show ev z f ∈ L.map (ev z) from hq.symm ▸ hf z hz)
    obtain ⟨w,hw⟩ := (eval_kernel z (f-y)).mp (by rw [map_sub,hy',sub_self])
    exact ⟨w,by rw [hw,sub_sub_cancel]; exact hy⟩
  obtain ⟨m,y,hy,hy'⟩ := parameter_denominator hF hF' L hL (ev 0)
    (fun w ↦ by rw [eval_parameter,zero_smul]) hD f hdiv
  rw [← hy']
  exact hd m y hy

end Langlands.HarishChandra.Jacquet

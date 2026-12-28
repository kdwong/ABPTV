import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.BoundaryExponent
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PositivePerturbation
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.GradedPairing

/-! # Ordinary comparison for singular gradings from regular Jacquet pairings -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V W : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {σ : g →ₗ⁅ℂ⁆ End ℂ V} {τ : g →ₗ⁅ℂ⁆ End ℂ W}
  {M N : Set g} {a b c d : g} {χ : ℂ}
  (h : PositivePerturbation M a b) (k : PositivePerturbation N c d)

set_option maxHeartbeats 900000 in
/-- It suffices to pair the locally finite completions for strictly
positive gradings of the two minimal nilradicals.

Blueprint: harish_chandra.boundary_pairing
-/
theorem boundary_pairing
    [Module.Finite ℂ (V ⧸ power (σ '' M) 1)]
    [Module.Finite ℂ (W ⧸ power (τ '' N) 1)]
    (hp : ∀ t : ℝ, ∀ ht : 0 < t, GradedPairing (positive_stable σ (h.positive ht))
      (positive_stable τ (k.positive ht)))
    (f : Dual ℂ V) (hf : f ≠ 0) (hu : ∀ v ∈ power (σ '' M) 1, f v = 0)
    (he : ∀ v, f (σ a v) = χ • f v) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ g : Dual ℂ W, g ≠ 0 ∧
      (∀ w ∈ power (τ '' N) 1, g w = 0) ∧ ∀ w, g (τ c w) = (χ - r) • g w := by
  refine boundary_exponent (U := power (σ '' M) 1) (L := power (τ '' N) 1)
    (h.actions_commute σ) (k.actions_commute τ)
    (fun _ hv ↦ h.stable σ 1 hv) (fun _ hv ↦ positive_stable σ h.interior 1 hv)
    (fun _ hv ↦ k.stable τ 1 hv) (fun _ hv ↦ positive_stable τ k.interior 1 hv)
    ?_ f hf hu he
  intro t ht μ v hv h₁ h₂
  obtain ⟨_,hS,hs⟩ := positive_grading σ (h.positive ht)
  obtain ⟨_,hT,ht'⟩ := positive_grading τ (k.positive ht)
  have p := quotient_polynomial (U := power (σ '' M) 1) (A := σ (a + (t : ℂ) • b))
    (fun _ hx ↦ positive_stable σ (h.positive ht) 1 hx)
  have q := quotient_polynomial (U := power (τ '' N) 1) (A := τ (c + (t : ℂ) • d))
    (fun _ hx ↦ positive_stable τ (k.positive ht) 1 hx)
  rw [← map_smul σ,← map_add σ] at h₂
  rw [← map_smul τ,← map_add τ]
  exact (hp t ht).ordinary hs hS p ht' hT q v hv h₁ h₂

end Langlands.HarishChandra.Jacquet

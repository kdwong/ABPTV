import LanglandsLean.RepresentationTheory.HarishChandra.Families.AffineInduction
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Polynomial coefficients of traces with noncommuting entries -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω K g V ι : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι]

/-- Polynomial dependence on the parameter is preserved by traces
of powers of a fixed matrix of Lie elements.

Blueprint: harish_chandra.polynomial_trace
-/
theorem polynomial_trace (ρ : Representation ℂ K V) (σ : Ω → g →ₗ⁅ℂ⁆ End ℂ V)
    (R : Subalgebra ℂ (Ω → ℂ))
    (hp : ∀ (w : FreeMonoid (K ⊕ g)) (v : V) (f : Dual ℂ V),
      (fun z ↦ f (joint ρ (σ z) w v)) ∈ R)
    (A : Matrix ι ι g) (d : ℕ) (v : V) (f : Dual ℂ V) :
    (fun z ↦ f ((A.map (σ z) ^ d).trace v)) ∈ R := by
  have h (n : ℕ) (j k : ι) (w : FreeMonoid (K ⊕ g)) :
      (fun z ↦ f ((A.map (σ z) ^ n) j k (joint ρ (σ z) w v))) ∈ R := by
    induction n generalizing k w with
    | zero =>
      by_cases hj : j = k
      · subst k
        simpa using hp w v f
      simp [hj]
      exact R.zero_mem
    | succ n ih =>
      let b (r : ι) := FreeMonoid.of (Sum.inr (A r k) : K ⊕ g)
      have he : (fun z ↦ f ((A.map (σ z) ^ (n+1)) j k (joint ρ (σ z) w v))) =
          ∑ r, fun z ↦ f ((A.map (σ z) ^ n) j r (joint ρ (σ z) (b r * w) v)) := by
        funext z
        simp only [pow_succ,Matrix.mul_apply,LinearMap.sum_apply,map_sum,Finset.sum_apply,
          Matrix.map_apply,End.mul_apply,map_mul]
        rfl
      rw [he]
      exact R.sum_mem fun r _ ↦ ih r (b r * w)
  have he : (fun z ↦ f ((A.map (σ z) ^ d).trace v)) =
      ∑ r, fun z ↦ f ((A.map (σ z) ^ d) r r (joint ρ (σ z) 1 v)) := by
    funext z
    simp only [Matrix.trace,Matrix.diag_apply,LinearMap.sum_apply,map_sum,
      Finset.sum_apply,map_one,End.one_apply]
  rw [he]
  exact R.sum_mem fun r _ ↦ h d r r 1

end Langlands.HarishChandra.Osborne

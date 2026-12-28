import LanglandsLean.RepresentationTheory.HarishChandra.Families.ProjectedEquations

/-! # Rationality of a family of intertwining equations -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {Ω D U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]

set_option maxHeartbeats 600000 in
/-- A scalar commutant at one parameter suffices for rationality of
ratios of arbitrary coefficients on the finite dimensional space.

Blueprint: harish_chandra.rational_commutant
-/
theorem rational_commutant (R : Subalgebra ℂ (Ω → ℂ)) (S : Set Ω) (z₀ : Ω)
    (A B : Ω → D → End ℂ U)
    (hA : ∀ d x (f : Dual ℂ U), (fun z ↦ f (A z d x)) ∈ R)
    (hB : ∀ d x (f : Dual ℂ U), (fun z ↦ f (B z d x)) ∈ R)
    (he : ∀ d, B z₀ d = A z₀ d)
    (hc : ∀ T : End ℂ U, (∀ d x, T (A z₀ d x) = A z₀ d (T x)) →
      ∃ a : ℂ, ∀ x, T x = a • x)
    (T : Ω → End ℂ U) (ht : ∀ z ∈ S, ∀ d x, T z (A z d x) = B z d (T z x))
    (u : U) (f : Dual ℂ U) (hf : f u ≠ 0) (v : U) (g : Dual ℂ U) :
    ∃ p ∈ R, ∃ q ∈ R, p z₀ ≠ 0 ∧ ∀ z ∈ S, p z * g (T z v) = q z * f (T z u) := by
  refine projected_equations R S z₀ A B hA hB u f ?_ T ht v g
  intro X hX h
  obtain ⟨a,ha⟩ := hc X (fun d x ↦ (hX d x).trans (congrArg (fun b : End ℂ U ↦ b (X x)) (he d)))
  rw [ha, map_smul, smul_eq_mul] at h
  exact LinearMap.ext fun x ↦ by rw [ha, (mul_eq_zero.mp h).resolve_right hf, zero_smul]; rfl

end Langlands.HarishChandra

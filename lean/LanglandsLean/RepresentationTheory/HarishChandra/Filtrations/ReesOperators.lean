import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPower
import Mathlib.Algebra.Lie.OfAssociative

/-! # Homogeneous operators in the Rees construction -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Shift the sequence by d, applying T to its coefficients.

Blueprint: harish_chandra.rees_operators
-/
def shift (d : ℕ) : End ℂ V →ₗ[ℂ] End ℂ (ℕ → V) where
  toFun T :=
    { toFun := fun f n ↦ if d ≤ n then T (f (n-d)) else 0
      map_add' := fun f g ↦ funext fun n ↦ by
        by_cases h : d ≤ n <;> simp [h]
      map_smul' := fun c f ↦ funext fun n ↦ by
        by_cases h : d ≤ n <;> simp [h] }
  map_add' T U := LinearMap.ext fun f ↦ funext fun n ↦ by
    change (if d ≤ n then (T+U) _ else 0) =
      (if d ≤ n then T _ else 0) + (if d ≤ n then U _ else 0)
    split <;> simp
  map_smul' c T := LinearMap.ext fun f ↦ funext fun n ↦ by
    change (if d ≤ n then (c • T) _ else 0) = c • (if d ≤ n then T _ else 0)
    split <;> simp

private theorem shift_mul (i j : ℕ) (T U : End ℂ V) :
    shift i T * shift j U = shift (i+j) (T*U) := by
  refine LinearMap.ext fun f ↦ funext fun n ↦ ?_
  change (if i ≤ n then T (if j ≤ n-i then U (f (n-i-j)) else 0) else 0) =
    if i+j ≤ n then T (U (f (n-(i+j)))) else 0
  by_cases h : i+j ≤ n
  · rw [if_pos h, if_pos (show i ≤ n by omega), if_pos (show j ≤ n-i by omega), Nat.sub_sub]
  rw [if_neg h]
  split
  · rw [if_neg (show ¬ j ≤ n-i by omega), map_zero]
  · rfl

/-- The bracket adds degrees.

Blueprint: harish_chandra.rees_operators
-/
theorem shift_bracket (i j : ℕ) (T U : End ℂ V) :
    ⁅shift i T, shift j U⁆ = shift (i+j) ⁅T,U⁆ := by
  rw [Ring.lie_def, Ring.lie_def, shift_mul, shift_mul, add_comm j, map_sub]

/-- Operators in degrees zero and one generating the Rees action.

Blueprint: harish_chandra.rees_operators
-/
def reesGenerators {u : Type*} [LieRing u] [LieAlgebra ℂ u]
    (σ : u →ₗ⁅ℂ⁆ End ℂ V) : Set (End ℂ (ℕ → V)) :=
  (shift 0 '' Set.range σ) ∪ (shift 1 '' Set.range σ)

end Langlands.HarishChandra.Jacquet

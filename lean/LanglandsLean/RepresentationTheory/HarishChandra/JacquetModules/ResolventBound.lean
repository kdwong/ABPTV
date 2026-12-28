import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ResolventPolynomial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! # A seminorm estimate for truncated powers of a resolvent -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (A : End ℂ V) (p : Seminorm ℂ V)
    {h : ℝ}

local notation "P" => resolventPolynomial A h

/-- The homogeneous term of top degree.

Blueprint: harish_chandra.resolvent_bound
-/
theorem resolvent_difference (hh : 0 ≤ h) (m k : ℕ) (v : V) :
    p (P (m+1) k v - P m k v) ≤ 2^k * (2*h)^(m+1) * p ((A^(m+1)) v) := by
  induction m generalizing k v with
  | zero =>
    induction k with
    | zero =>
      rw [resolvent_zero,resolvent_zero,sub_self,map_zero]
      exact mul_nonneg (by positivity) (apply_nonneg _ _)
    | succ k ih =>
      rw [resolvent_succ,sub_right_comm]
      change p (P 1 k v - v - (h : ℂ) • A v) ≤ _
      refine (map_sub_le_add p _ _).trans ?_
      rw [map_smul_eq_mul,Complex.norm_real,Real.norm_of_nonneg hh]
      refine (add_le_add ih (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hh (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := k)))
          (apply_nonneg p (A v)))).trans ?_
      rw [zero_add,pow_one,pow_one,pow_succ]
      have h₁ : 0 ≤ 2^k * h * p (A v) :=
        mul_nonneg (by positivity) (apply_nonneg _ _)
      linarith
  | succ m ih =>
    induction k with
    | zero =>
      rw [resolvent_zero,resolvent_zero,sub_self,map_zero]
      exact mul_nonneg (by positivity) (apply_nonneg _ _)
    | succ k ih' =>
      rw [resolvent_succ,resolvent_succ A h m k v,sub_sub_sub_comm,← smul_sub]
      refine (map_sub_le_add p _ _).trans ?_
      rw [map_smul_eq_mul,Complex.norm_real,Real.norm_of_nonneg hh]
      refine (add_le_add ih' (mul_le_mul_of_nonneg_left (ih (k+1) (A v)) hh)).trans ?_
      rw [pow_succ A (m+1),Module.End.mul_apply,pow_succ (2:ℝ) k,pow_succ (2*h) (m+1)]
      exact le_of_eq (by ring)

/-- The bound for the polynomial at an accretive operator.

Blueprint: harish_chandra.resolvent_bound
-/
theorem resolvent_bound (hh : 0 ≤ h) (ha : ∀ x, p x ≤ p (x + (h : ℂ) • A x))
    (m k : ℕ) (v : V) :
    p (P m k v) ≤ p v + 2^k * (2*h)^(m+1) * p ((A^(m+1)) v) := by
  cases m with
  | zero => exact le_add_of_nonneg_right (mul_nonneg (by positivity) (apply_nonneg _ _))
  | succ m =>
    induction k with
    | zero =>
      rw [resolvent_zero]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (apply_nonneg _ _))
    | succ k ih =>
      refine (ha _).trans ?_
      rw [resolvent_commute,resolvent_succ A h m k v,sub_add_eq_add_sub,add_sub_assoc,
        ← smul_sub]
      refine (map_add_le_add p _ _).trans ?_
      rw [map_smul_eq_mul,Complex.norm_real,Real.norm_of_nonneg hh]
      refine (add_le_add ih (mul_le_mul_of_nonneg_left
        (resolvent_difference A p hh m (k+1) (A v)) hh)).trans ?_
      rw [pow_succ A (m+1),Module.End.mul_apply,pow_succ (2:ℝ) k,pow_succ (2*h) (m+1)]
      exact le_of_eq (by ring)

end Langlands.HarishChandra.Jacquet

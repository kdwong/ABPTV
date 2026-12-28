import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Independence of solutions of an inhomogeneous shift equation -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Formal

/-- The forward shift on sequences.

Blueprint: harish_chandra.shift_independent
-/
def shift : End ℂ (ℕ → ℂ) where
  toFun c
    | 0 => 0
    | n+1 => c n
  map_add' _ _ := funext fun n ↦ by cases n <;> simp
  map_smul' _ _ := funext fun n ↦ by cases n <;> simp

/-- The solution of the inhomogeneous shift equation.

Blueprint: harish_chandra.shift_independent
-/
def solution (d : ℕ → ℂ) (z : ℂ) : ℕ → ℂ
  | 0 => d 0
  | n+1 => d (n+1) + z * solution d z n

/-- The equation determines every term.

Blueprint: harish_chandra.shift_independent
-/
theorem eq_solution {c d : ℕ → ℂ} {z : ℂ} :
    (1 - z • shift : End ℂ (ℕ → ℂ)) c = d ↔ c = solution d z := by
  constructor
  · intro h
    funext n
    induction n with
    | zero =>
      have he : c 0 - z * 0 = d 0 := congrFun h 0
      simpa only [mul_zero,sub_zero,solution] using he
    | succ n ih =>
      have he : c (n+1) - z * c n = d (n+1) := congrFun h (n+1)
      rw [solution,← ih]
      exact sub_eq_iff_eq_add.mp he
  · intro hc
    subst c
    funext n
    cases n with
    | zero => exact show d 0 - z * 0 = d 0 by simp
    | succ n =>
      change solution _ z (n+1) - z * solution _ z n = _
      rw [solution,add_sub_cancel_right]

/-- Independence over the entire parameter set follows by eliminating
one term from any finite relation.

Blueprint: harish_chandra.shift_independent
-/
theorem independent {d : ℕ → ℂ} (hd : d 0 ≠ 0) : LinearIndependent ℂ (solution d) := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro f h
    have hc (n : ℕ) : ∑ z ∈ insert a s, f z * solution d z n = 0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun h n
    have hs : ∑ z ∈ insert a s, f z = 0 := by
      refine (mul_eq_zero.mp (show (∑ z ∈ insert a s, f z) * d 0 = 0 from ?_)).resolve_right hd
      simpa only [Finset.sum_mul,solution] using hc 0
    have hz (n : ℕ) : ∑ z ∈ insert a s, f z * z * solution d z n = 0 := by
      have he := hc (n+1)
      simp only [solution,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hs,zero_mul,zero_add,
        ← mul_assoc] at he
      exact he
    let g := fun z ↦ f z * (z-a)
    have hg : ∑ z ∈ s, g z • solution d z = 0 := by
      funext n
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      have he : ∑ z ∈ insert a s, g z * solution d z n = 0 := by
        simp only [g,mul_sub,sub_mul,Finset.sum_sub_distrib,hz,mul_right_comm (f _) a,
          ← Finset.sum_mul,hc,zero_mul,sub_zero]
      rw [Finset.sum_insert ha] at he
      simpa only [g,sub_self,mul_zero,zero_mul,zero_add] using he
    have ht (z) (hz : z ∈ s) : f z = 0 :=
      (mul_eq_zero.mp (ih g hg z hz)).resolve_right
        (sub_ne_zero.mpr (fun he ↦ ha (he ▸ hz)))
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h'
    · rwa [Finset.sum_insert ha,Finset.sum_eq_zero ht,add_zero] at hs
    · exact ht _ h'

end Langlands.HarishChandra.Formal

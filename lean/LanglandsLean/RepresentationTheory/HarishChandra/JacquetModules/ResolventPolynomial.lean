import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite polynomial estimate for powers of a resolvent -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (A : End ℂ V) (h : ℝ)

/-- The truncation of degree m for the kth power of the resolvent.

Blueprint: harish_chandra.resolvent_polynomial
-/
def resolventPolynomial : ℕ → ℕ → V → V
  | 0, _, v => v
  | m+1, k, v => v - (h : ℂ) • ∑ j ∈ Finset.range k, resolventPolynomial m (j+1) (A v)

local notation "P" => resolventPolynomial A h

/-- The zeroth power is the identity.

Blueprint: harish_chandra.resolvent_step
-/
theorem resolvent_zero (m : ℕ) (v : V) : P m 0 v = v := by
  cases m <;> simp [resolventPolynomial]

/-- Increasing the power by one.

Blueprint: harish_chandra.resolvent_step
-/
theorem resolvent_succ (m k : ℕ) (v : V) :
    P (m+1) (k+1) v = P (m+1) k v - (h : ℂ) • P m (k+1) (A v) := by
  rw [resolventPolynomial,resolventPolynomial,Finset.sum_range_succ,smul_add,sub_add_eq_sub_sub]

/-- Commutation with the generating operator.

Blueprint: harish_chandra.resolvent_step
-/
theorem resolvent_commute (m k : ℕ) (v : V) : A (P m k v) = P m k (A v) := by
  induction m generalizing k v with
  | zero => rfl
  | succ m ih =>
    simp only [resolventPolynomial,map_sub,map_smul,map_sum,ih]

/-- Lower bound at a negative eigenvalue.

Blueprint: harish_chandra.resolvent_step
-/
theorem resolvent_eigenvalue (hh : 0 ≤ h) {r : ℝ} (hr : 0 ≤ r)
    (l : Dual ℂ V) (hl : ∀ v, l (A v) = -(r : ℂ) * l v) (m k : ℕ) (v : V) :
    ∃ a : ℝ, 1 + k * h * r ≤ a ∧ l (P (m+1) k v) = (a : ℂ) * l v := by
  induction m generalizing k v with
  | zero =>
    induction k with
    | zero => exact ⟨1,by simp,by simp [resolvent_zero]⟩
    | succ k ih =>
      obtain ⟨a,ha,he⟩ := ih
      refine ⟨a+h*r,?_,?_⟩
      · rw [Nat.cast_succ]
        linarith
      rw [resolvent_succ,map_sub,map_smul,smul_eq_mul,he,resolventPolynomial,hl,
        Complex.ofReal_add,Complex.ofReal_mul]
      ring
  | succ m ih =>
    induction k with
    | zero => exact ⟨1,by simp,by simp [resolvent_zero]⟩
    | succ k ih' =>
      obtain ⟨a,ha,he⟩ := ih'
      obtain ⟨b,hb,hf⟩ := ih (k+1) (A v)
      refine ⟨a+h*r*b,?_,?_⟩
      · have h₀ := mul_nonneg hh hr
        have h₁ : 1 ≤ b := (le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hh) hr)).trans hb
        have h₂ := le_mul_of_one_le_right h₀ h₁
        rw [Nat.cast_succ]
        linarith
      rw [resolvent_succ,map_sub,map_smul,smul_eq_mul,he,hf,hl,
        Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul]
      ring

end Langlands.HarishChandra.Jacquet

/-
Copyright (c) 2021 Oliver Nash. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oliver Nash, Jonathan Reich
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
The generic E-family from Mathlib commit
1b1ccf4b088b32fa3f23f2de1127433254a81e1e, with its original matrix formula.
The equalities at ranks six, seven and eight identify the existing 4.33 matrices.
This is needed by the pinned finite root-system classification.
-/

public section

open Matrix

namespace CartanMatrix

@[expose] def E (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  .of fun i j ↦
    if i = j then 2
    else if (i.val = 0 ∧ j.val = 2) ∨ (j.val = 0 ∧ i.val = 2) ∨
      (i.val = 1 ∧ j.val = 3) ∨ (j.val = 1 ∧ i.val = 3) ∨
      (2 ≤ i.val ∧ i.val + 1 = j.val) ∨ (2 ≤ j.val ∧ j.val + 1 = i.val)
    then -1 else 0

@[simp] theorem E_diag (n : ℕ) (i : Fin n) : E n i i = 2 := by simp [E]

theorem E_off_diag_nonpos (n : ℕ) (i j : Fin n) (h : i ≠ j) : E n i j ≤ 0 := by
  simp only [E, of_apply, if_neg h]
  split_ifs <;> norm_num

@[simp] theorem E_transpose (n : ℕ) : (E n).transpose = E n := by
  ext i j
  simp only [E, transpose_apply, of_apply]
  grind

theorem E_isSymm (n : ℕ) : (E n).IsSymm := E_transpose n

theorem isSimplyLaced_E (n : ℕ) : (E n).IsSimplyLaced := by
  intro i j hij
  simp only [E, of_apply, if_neg hij]
  split_ifs <;> simp

theorem E_six_eq : E 6 = E₆ := by decide
theorem E_seven_eq : E 7 = E₇ := by decide
theorem E_eight_eq : E 8 = E₈ := by decide

end CartanMatrix

import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Weights.Cartan
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith

/-! # The trace-zero diagonal Cartan subalgebra in type A -/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℝ
local notation "L" => LieAlgebra.SpecialLinear.sl J ℝ

/-- Diagonal matrices over a commutative ring have zero Lie bracket. -/
theorem matrix_lie_eq_zero_of_isDiag {R : Type*} [CommRing R]
    {X Y : Matrix J J R} (hx : X.IsDiag) (hy : Y.IsDiag) : ⁅X, Y⁆ = 0 := by
  change X * Y - Y * X = 0
  rw [← hx.diagonal_diag, ← hy.diagonal_diag]
  exact sub_eq_zero.mpr (Matrix.commute_diagonal _ _).eq

/-- The diagonal subalgebra of the trace-zero matrix Lie algebra.

Blueprint: unitary_shimura.type_a_diagonal_lie_cartan
-/
def typeADiagonalLieCartan : LieSubalgebra ℝ L where
  carrier := {A | (A : M).IsDiag}
  add_mem' := fun hA hB ↦ hA.add hB
  zero_mem' := Matrix.isDiag_zero
  smul_mem' := fun t _ hA ↦ hA.smul t
  lie_mem' := by
    intro X Y hA hB
    change (⁅(X : M), (Y : M)⁆).IsDiag
    rw [matrix_lie_eq_zero_of_isDiag hA hB]
    exact Matrix.isDiag_zero

/-- The diagonal subalgebra is abelian and self-normalizing.

Blueprint: unitary_shimura.type_a_diagonal_lie_cartan
-/
theorem typeADiagonalLieCartan_isCartan :
    (typeADiagonalLieCartan (J := J)).IsCartanSubalgebra := by
  let H := typeADiagonalLieCartan (J := J)
  let : IsLieAbelian H := ⟨fun A B ↦ Subtype.ext
    (Subtype.ext (matrix_lie_eq_zero_of_isDiag A.property B.property))⟩
  refine ⟨inferInstance, le_antisymm ?_ H.le_normalizer⟩
  intro A hA
  change (A : M).IsDiag
  intro i k hik
  let B : M := Matrix.single i i 1 - Matrix.single k k 1
  have htr : B.trace = 0 := by
    simp only [B, Matrix.trace_sub, Matrix.trace_single_eq_same, sub_self]
  let Y : L := ⟨B, htr⟩
  have hB : B.IsDiag := by
    dsimp only [B]
    rw [← Matrix.diagonal_single, ← Matrix.diagonal_single]
    exact (Matrix.isDiag_diagonal _).sub (Matrix.isDiag_diagonal _)
  have hY : Y ∈ H := hB
  have hAY : ⁅A, Y⁆ ∈ H := (H.mem_normalizer_iff A).mp hA Y hY
  have hz : (((A : M) * B - B * (A : M)) i k) = 0 := hAY hik
  have hi : B i i = 1 := by simp [B, Ne.symm hik]
  have hk : B k k = -1 := by simp [B, hik]
  rw [← hB.diagonal_diag, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.diag_apply, Matrix.diag_apply, hi, hk] at hz
  linarith

/-- The eigenspace of eigenvalue two for the standard diagonal direction
is supported on the corresponding ordered matrix entry.

Blueprint: unitary_shimura.type_a_diagonal_lie_cartan
-/
theorem typeA_eigenvalue_two_support (p q : J) (hpq : p ≠ q) (X : M)
    (hX : let d : J → ℝ := Pi.single p 1 - Pi.single q 1
          Matrix.diagonal d * X - X * Matrix.diagonal d = (2 : ℝ) • X) :
    X = Matrix.single p q (X p q) := by
  let d : J → ℝ := Pi.single p 1 - Pi.single q 1
  change Matrix.diagonal d * X - X * Matrix.diagonal d = (2 : ℝ) • X at hX
  have hp (i : J) (hi : i ≠ p) : d i ≤ 0 := by
    by_cases hq : i = q
    · subst i
      simp [d, Ne.symm hpq]
    · simp [d, hi, hq]
  have hq (i : J) (hi : i ≠ q) : 0 ≤ d i := by
    by_cases hj : i = p
    · subst i
      simp [d, hpq]
    · simp [d, hi, hj]
  have hle (i : J) : d i ≤ 1 := by
    by_cases hi : i = p
    · subst i
      simp [d, hpq]
    · exact (hp i hi).trans (by norm_num)
  have hge (i : J) : -1 ≤ d i := by
    by_cases hi : i = q
    · subst i
      simp [d, Ne.symm hpq]
    · exact (by norm_num : (-1 : ℝ) ≤ 0).trans (hq i hi)
  ext i k
  by_cases hik : i = p ∧ k = q
  · obtain ⟨rfl, rfl⟩ := hik
    simp
  have hne : d i - d k ≠ 2 := by
    intro he
    by_cases hi : i = p
    · have hk : k ≠ q := fun h ↦ hik ⟨hi,h⟩
      linarith [hle i, hq k hk]
    · linarith [hp i hi, hge k]
  have he : d i * X i k - X i k * d k = 2 * X i k := by
    simpa only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, smul_eq_mul] using congrArg (fun A : M ↦ A i k) hX
  have hz : (d i - d k - 2) * X i k = 0 := by linarith
  have hv : X i k = 0 := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  have hik' : ¬(p = i ∧ q = k) := fun h ↦ hik ⟨h.1.symm, h.2.symm⟩
  simpa only [Matrix.single_apply, if_neg hik'] using hv

/-- A normalized rank-one triple for this ordered matrix root has the
standard compact generator up to reversal of sign.

Blueprint: unitary_shimura.type_a_diagonal_lie_cartan
-/
theorem typeA_normalizedMatrixTriple_compactGenerator_sign (p q : J) (hpq : p ≠ q)
    (E F H : M) (he : E ≠ 0) (hf : F = Eᵀ)
    (hroot : let d : J → ℝ := Pi.single p 1 - Pi.single q 1
      Matrix.diagonal d * E - E * Matrix.diagonal d = (2 : ℝ) • E)
    (hEF : H = E * F - F * E) (hHE : H * E - E * H = (2 : ℝ) • E) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
      E - F = c • (Matrix.single p q 1 - Matrix.single q p 1) := by
  let c := E p q
  have hE : E = Matrix.single p q c := typeA_eigenvalue_two_support p q hpq E hroot
  have hc : c ≠ 0 := fun h ↦ he (by rw [hE, h, Matrix.single_zero])
  have hF : F = Matrix.single q p c := by rw [hf, hE, Matrix.transpose_single]
  have hH : H = Matrix.single p p (c * c) - Matrix.single q q (c * c) := by
    rw [hEF, hE, hF, Matrix.single_mul_single_same, Matrix.single_mul_single_same]
  have hv := congrArg (fun A : M ↦ A p q) hHE
  rw [hH, hE, sub_mul, mul_sub] at hv
  simp [Ne.symm hpq] at hv
  have hz : (c * c - 1) * c = 0 := by nlinarith
  have hsq : c * c = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hc)
  have hfactors : (c - 1) * (c + 1) = 0 := by nlinarith
  have hsign : c = 1 ∨ c = -1 := by
    rcases mul_eq_zero.mp hfactors with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  refine ⟨c, hsign, ?_⟩
  rw [hE, hF, smul_sub, Matrix.smul_single, Matrix.smul_single]
  simp

end Langlands.RealCoveringGroups

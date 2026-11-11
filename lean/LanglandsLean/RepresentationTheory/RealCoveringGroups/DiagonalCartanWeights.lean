import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Data.Real.Basic

/-!
# Positive generalized root spaces in a diagonal realization

The power criterion for the original generalized root spaces determines
the weight difference at each nonzero matrix entry. Strictly weight-raising
matrices therefore give the positive root-space sum for the original
Cartan element, without a Killing-form hypothesis.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

private theorem diagonal_commutator_apply {n : ℕ} (w : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (⁅Matrix.diagonal w, X⁆ : Matrix (Fin n) (Fin n) ℝ) i j =
      (w i - w j) * X i j := by
  change (Matrix.diagonal w * X - X * Matrix.diagonal w) i j = _
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, sub_mul, mul_comm (w j)]

/-- A nonzero matrix entry of a generalized weight vector has the weight
difference given by the value of that weight on the original Cartan element.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem matrix_weight_sub_eq_of_mem_rootSpace
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] (H : a)
    {n : ℕ} (D : L →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (hH : D (H : L) = Matrix.diagonal w)
    (χ : a → ℝ) {x : L} (hx : x ∈ rootSpace a χ)
    (i j : Fin n) (hij : D x i j ≠ 0) :
    w i - w j = χ H := by
  let A : Module.End ℝ L := toEnd ℝ a L H - χ H • 1
  let q : ℝ := w i - w j - χ H
  have hstep (y : L) : D (A y) i j = q * D y i j := by
    change D (⁅(H : L), y⁆ - χ H • y) i j = q * D y i j
    rw [map_sub, map_smul, D.map_lie, hH, Matrix.sub_apply,
      Matrix.smul_apply, diagonal_commutator_apply, smul_eq_mul]
    dsimp only [q]
    ring
  have hpow (k : ℕ) (y : L) : D ((A ^ k) y) i j = q ^ k * D y i j := by
    induction k with
    | zero => simp
    | succ k ih =>
        simp only [pow_succ', Module.End.mul_apply, hstep, ih]
        ring
  obtain ⟨k, hk⟩ := (mem_genWeightSpace L χ x).mp hx H
  have hkA : (A ^ k) x = 0 := hk
  have hz : q ^ k * D x i j = 0 := by
    rw [← hpow, hkA, map_zero, Matrix.zero_apply]
  have hq : q = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz).resolve_right hij)
  dsimp only [q] at hq
  linarith

set_option maxHeartbeats 1400000 in
/-- In a faithful diagonal realization of an original Cartan element,
the strictly weight-raising subspace is the sum of the generalized root
spaces positive on that element. No Killing-form hypothesis is required.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem strictWeightRaising_eq_iSup_positiveRootSpace_of_diagonal
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (H : a) {n : ℕ} (D : L →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ)
    (hD : Function.Injective D) (w : Fin n → ℝ)
    (hH : D (H : L) = Matrix.diagonal w)
    (V : Submodule ℝ L) (hV : ∀ x : L, x ∈ V ↔ ∀ i j, w i ≤ w j → D x i j = 0) :
    V = ⨆ α : {α : a.root // 0 < (α.1 : a → ℝ) H},
      (rootSpace a (α.1.1 : a → ℝ)).toSubmodule := by
  classical
  have he (α : Weight ℝ a L) {x : L} (hx : x ∈ rootSpace a α) (i j : Fin n) :
      (w i - w j) * D x i j = α H * D x i j := by
    by_cases hij : D x i j = 0
    · simp only [hij, mul_zero]
    · rw [matrix_weight_sub_eq_of_mem_rootSpace a H D w hH α hx i j hij]
  let W : LieSubmodule ℝ a L := {
    toSubmodule := V
    lie_mem := by
      intro x y hy
      have hxzero : (x : L) ∈ rootSpace a (0 : a → ℝ) := by
        rw [rootSpace_zero_eq]
        exact x.property
      have hxblock (i j : Fin n) (h : w i ≠ w j) : D (x : L) i j = 0 := by
        by_contra hne
        have hw := matrix_weight_sub_eq_of_mem_rootSpace a H D w hH 0 hxzero i j hne
        change w i - w j = 0 at hw
        exact h (sub_eq_zero.mp hw)
      apply (hV _).mpr
      intro i j hij
      change D (⁅(x : L), y⁆ : L) i j = 0
      rw [D.map_lie]
      change (D (x : L) * D y - D y * D (x : L)) i j = 0
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
      have h₁ : (∑ k, D (x : L) i k * D y k j) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        by_cases hw : w i = w k
        · rw [(hV y).mp hy k j (hw ▸ hij), mul_zero]
        · rw [hxblock i k hw, zero_mul]
      have h₂ : (∑ k, D y i k * D (x : L) k j) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        by_cases hw : w k = w j
        · rw [(hV y).mp hy i k (hw.symm ▸ hij), zero_mul]
        · rw [hxblock k j hw, mul_zero]
      rw [h₁, h₂, sub_zero] }
  refine le_antisymm ?_ ?_
  · change W.toSubmodule ≤ _
    have hd := congrArg LieSubmodule.toSubmodule (eq_iSup_inf_genWeightSpace (N := W))
    rw [hd, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun α x hx ↦ ?_
    change x ∈ V ∧ x ∈ rootSpace a α at hx
    by_cases hpos : 0 < α H
    · have hα : α.IsNonZero := by
        intro hzero
        have hz := (Weight.coe_eq_zero_iff α).mpr hzero
        have hh := congrArg (fun f : a → ℝ ↦ f H) hz
        exact hpos.ne' hh
      let β : a.root := ⟨α, by simpa [LieSubalgebra.root] using hα⟩
      let γ : {α : a.root // 0 < (α.1 : a → ℝ) H} := ⟨β, hpos⟩
      exact (le_iSup (fun γ : {α : a.root // 0 < (α.1 : a → ℝ) H} ↦
        (rootSpace a (γ.1.1 : a → ℝ)).toSubmodule) γ) hx.2
    · suffices hzero : x = 0 by simp [hzero]
      apply hD
      rw [map_zero]
      apply Matrix.ext
      intro i j
      rw [Matrix.zero_apply]
      by_cases hij : w i ≤ w j
      · exact (hV x).mp hx.1 i j hij
      · by_contra hne
        have hdiff := mul_right_cancel₀ hne (he α hx.2 i j)
        exact hpos (by linarith)
  · refine iSup_le fun α x hx ↦ (hV x).mpr ?_
    intro i j hij
    by_contra hne
    have hdiff := mul_right_cancel₀ hne (he α.1.1 hx i j)
    have hpos : 0 < α.1.1 H := α.2
    linarith

end Langlands.RealCoveringGroups

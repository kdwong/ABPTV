import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Compact closure of the original matrix contraction range

The actual matrix entries and their actual inverses lie in finite
compact boxes. The existing closed embedding of matrix units gives
compact closure in the original general linear group. In the reverse
direction, an explicit logarithmic parameter detects each forbidden
original entry.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped NNReal

namespace Langlands.RealCoveringGroups

/-- Positive real exponential growth cannot multiply a nonzero scalar
and remain uniformly bounded on all nonnegative original parameters.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem eq_zero_of_exp_mul_uniformly_bounded
    (c a C : ℝ) (hc : 0 < c)
    (hbound : ∀ t : ℝ, 0 ≤ t → |Real.exp (t * c) * a| ≤ C) : a = 0 := by
  by_contra ha
  have habs : 0 < |a| := abs_pos.mpr ha
  let q := (|C| + 1) / |a|
  have hq : 0 < q := div_pos (by positivity) habs
  let u := max 0 (Real.log q)
  let t := u / c
  have ht : 0 ≤ t := div_nonneg (le_max_left _ _) hc.le
  have htc : t * c = u := div_mul_cancel₀ _ hc.ne'
  have he : q ≤ Real.exp u := by
    calc
      q = Real.exp (Real.log q) := (Real.exp_log hq).symm
      _ ≤ Real.exp u := Real.exp_le_exp.mpr (le_max_right _ _)
  have hmul : |C| + 1 ≤ Real.exp u * |a| := by
    have h := mul_le_mul_of_nonneg_right he habs.le
    simpa only [q, div_mul_cancel₀ _ habs.ne'] using h
  have hb := hbound t ht
  rw [htc, abs_mul, abs_of_pos (Real.exp_pos _)] at hb
  have hC : C ≤ |C| := le_abs_self C
  linarith

set_option backward.isDefEq.respectTransparency false in
/-- Entrywise bounds on the original matrices and their original
inverses imply compact closure of the original matrix-unit range.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isCompact_closure_matrixUnits_range_of_entry_bounds
    {T : Type*} {n : ℕ}
    (γ : T → (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (hval : ∀ t i j, |(γ t : Matrix (Fin n) (Fin n) ℝ) i j| ≤ |A i j|)
    (hinv : ∀ t i j, |(↑((γ t)⁻¹) : Matrix (Fin n) (Fin n) ℝ) i j| ≤ |B i j|) :
    IsCompact (closure (Set.range γ)) := by
  let M := Matrix (Fin n) (Fin n) ℝ
  let box (A : M) : Set M := Set.pi Set.univ (fun i ↦
    Set.pi Set.univ (fun j ↦ Set.Icc (-|A i j|) |A i j|))
  have hbox (A : M) : IsCompact (box A) :=
    isCompact_univ_pi (fun _ ↦ isCompact_univ_pi (fun _ ↦ isCompact_Icc))
  have hmem (A Z : M) (hZ : ∀ i j, |Z i j| ≤ |A i j|) : Z ∈ box A := by
    intro i _ j _
    exact abs_le.mp (hZ i j)
  have hop : IsCompact (MulOpposite.op '' box B) :=
    (hbox B).image MulOpposite.continuous_op
  let P := box A ×ˢ (MulOpposite.op '' box B)
  have hP : IsCompact P := (hbox A).prod hop
  let K : Set Mˣ := Units.embedProduct M ⁻¹' P
  have hK : IsCompact K := Units.isClosedEmbedding_embedProduct.isCompact_preimage hP
  have hrange : Set.range γ ⊆ K := by
    rintro _ ⟨t, rfl⟩
    exact ⟨hmem A (γ t) (hval t),
      (↑((γ t)⁻¹) : M), hmem B _ (hinv t), rfl⟩
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hrange hK.isClosed)

set_option backward.isDefEq.respectTransparency false in
/-- The original triangular-entry conditions bound both actual
contraction matrices and actual inverse matrices, and hence give
compact closure in the original matrix unit group.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem matrixContraction_closure_compact_of_triangular_entries
    {n : ℕ} (w : Fin n → ℝ) (X : (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (γ : ℝ≥0 → (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hγ : ∀ t i j, (γ t : Matrix (Fin n) (Fin n) ℝ) i j =
      Real.exp ((t : ℝ) * (w j - w i)) * (X : Matrix (Fin n) (Fin n) ℝ) i j)
    (hγinv : ∀ t i j, (↑((γ t)⁻¹) : Matrix (Fin n) (Fin n) ℝ) i j =
      Real.exp ((t : ℝ) * (w j - w i)) * (↑(X⁻¹) : Matrix (Fin n) (Fin n) ℝ) i j)
    (htri : ∀ i j, w i < w j → (X : Matrix (Fin n) (Fin n) ℝ) i j = 0)
    (htriInv : ∀ i j, w i < w j → (↑(X⁻¹) : Matrix (Fin n) (Fin n) ℝ) i j = 0) :
    IsCompact (closure (Set.range γ)) := by
  have hbound (Y : Matrix (Fin n) (Fin n) ℝ)
      (hY : ∀ i j, w i < w j → Y i j = 0) (t : ℝ≥0) (i j : Fin n) :
      |Real.exp ((t : ℝ) * (w j - w i)) * Y i j| ≤ |Y i j| := by
    by_cases hlt : w i < w j
    · simp only [hY i j hlt, mul_zero, abs_zero, le_refl]
    · have hnonpos : (t : ℝ) * (w j - w i) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos t.property (sub_nonpos.mpr (le_of_not_gt hlt))
      have he : Real.exp ((t : ℝ) * (w j - w i)) ≤ 1 :=
        (Real.exp_le_one_iff).mpr hnonpos
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _) he
  apply isCompact_closure_matrixUnits_range_of_entry_bounds γ X (↑(X⁻¹))
  · intro t i j
    rw [hγ]
    exact hbound X htri t i j
  · intro t i j
    rw [hγinv]
    exact hbound (↑(X⁻¹)) htriInv t i j

set_option backward.isDefEq.respectTransparency false in
/-- Compact closure of the original contraction range forces every
original forbidden matrix entry to vanish.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem triangular_entries_of_matrixContraction_compact_closure
    {n : ℕ} (w : Fin n → ℝ) (X : (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (γ : ℝ≥0 → (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hγ : ∀ t i j, (γ t : Matrix (Fin n) (Fin n) ℝ) i j =
      Real.exp ((t : ℝ) * (w j - w i)) * (X : Matrix (Fin n) (Fin n) ℝ) i j)
    (hcompact : IsCompact (closure (Set.range γ))) :
    ∀ i j, w i < w j → (X : Matrix (Fin n) (Fin n) ℝ) i j = 0 := by
  intro i j hij
  let f (Y : (Matrix (Fin n) (Fin n) ℝ)ˣ) :=
    |(Y : Matrix (Fin n) (Fin n) ℝ) i j|
  have hf : Continuous f :=
    ((Units.continuous_val (M := Matrix (Fin n) (Fin n) ℝ)).matrix_elem i j).abs
  obtain ⟨C, hC⟩ := (hcompact.image hf).bddAbove
  apply eq_zero_of_exp_mul_uniformly_bounded (w j - w i) _ C (sub_pos.mpr hij)
  intro t ht
  have hbound : f (γ (NNReal.mk t ht)) ≤ C :=
    hC ⟨γ (NNReal.mk t ht), subset_closure ⟨NNReal.mk t ht, rfl⟩, rfl⟩
  simpa only [f, hγ, NNReal.coe_mk] using hbound

end Langlands.RealCoveringGroups

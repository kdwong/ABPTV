import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsbornePieceAction
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Powers of matrices of Lie algebra operators on the graded quotient -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g u V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V]
  (σ : g →ₗ⁅ℂ⁆ End ℂ V) (W : Submodule ℂ V) (i : u →ₗ⁅ℂ⁆ g)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι g)

set_option maxHeartbeats 850000 in
/-- Each entry of the matrix power on the generating space represents
the corresponding entry of the matrix of symbols in that degree.

Blueprint: harish_chandra.osborne_matrix
-/
theorem matrix_piece (n : ℕ) (v : W) (j k : ι) :
    ∃ h : (A.map σ ^ n) j k v.val ∈ filtration σ W n,
      piece σ W i n ⟨(A.map σ ^ n) j k v.val,h⟩ =
        (A.map (symbol σ W i) ^ n) j k (piece σ W i 0 ⟨v.val,v.property⟩) := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero,pow_zero,Matrix.one_apply,Matrix.one_apply]
    split
    · exact ⟨v.property,rfl⟩
    refine ⟨Submodule.zero_mem _,?_⟩
    exact map_zero (piece σ W i 0)
  | succ n ih =>
    choose hm he using ih
    have hh (l) := act_mem σ W (A j l) (hm l)
    obtain ⟨h,hp⟩ := piece_sum σ W i (n+1)
      (fun l ↦ σ (A j l) ((A.map σ ^ n) l k v.val)) hh
    rw [pow_succ',pow_succ',Matrix.mul_apply,Matrix.mul_apply,
      LinearMap.sum_apply,LinearMap.sum_apply]
    refine ⟨h,hp.trans (Finset.sum_congr rfl fun l _ ↦ ?_)⟩
    rw [End.mul_apply,Matrix.map_apply,← he,symbol_piece]

set_option maxHeartbeats 900000 in
/-- The compact invariance of trace operators gives vanishing of the
positive power sums on the generating space.

Blueprint: harish_chandra.osborne_matrix
-/
theorem trace_piece
    (hd : ∀ j k, j ≠ k → symbol σ W i (A j k) = 0)
    (n : ℕ) (hn : 0 < n) (ht : W ≤ W.comap (A.map σ ^ n).trace) (v : W) :
    (∑ j, (symbol σ W i (A j j)) ^ n) (piece σ W i 0 ⟨v.val,v.property⟩) = 0 := by
  have hM : A.map (symbol σ W i) = Matrix.diagonal (fun j ↦ symbol σ W i (A j j)) := by
    ext j k : 1
    by_cases h : j = k
    · subst k
      rw [Matrix.diagonal_apply_eq,Matrix.map_apply]
    rw [Matrix.diagonal_apply_ne _ h,Matrix.map_apply,hd j k h]
  have hm (v : W) : (A.map σ ^ n).trace v.val ∈ lower σ W i n := by
    cases n with
    | zero => exact (Nat.lt_irrefl _ hn).elim
    | succ n => exact previous σ W i n (filtration_mono σ W (Nat.zero_le n) (ht v.property))
  have hs : (A.map (symbol σ W i) ^ n).trace (piece σ W i 0 ⟨v.val,v.property⟩) = 0 := by
    choose hh he using fun j ↦ matrix_piece σ W i A n v j j
    obtain ⟨h,hp⟩ := piece_sum σ W i n (fun j ↦ (A.map σ ^ n) j j v.val) hh
    have hm' := hm v
    simp only [Matrix.trace,Matrix.diag_apply,LinearMap.sum_apply] at hm' ⊢
    rw [← (piece_zero σ W i n ⟨_,h⟩).mpr hm',hp]
    exact Finset.sum_congr rfl fun j _ ↦ (he j).symm
  rw [hM,Matrix.diagonal_pow,Matrix.trace_diagonal] at hs
  exact hs

end Langlands.HarishChandra.Osborne

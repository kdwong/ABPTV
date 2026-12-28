import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardFactorization

/-! # Inversions along an arbitrary length-additive factorization -/

noncomputable section

open RootPairing TauCeti

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- The inversion length is subadditive under multiplication.

Blueprint: unitary_shimura.block_inversions
-/
theorem inversion_subadditive (v w : P.weylGroup) :
    (inversions P b (v*w)).ncard ≤ (inversions P b v).ncard + (inversions P b w).ncard := by
  obtain ⟨l,rfl,el⟩ := exists_word_length_eq_inversion_count P b v
  obtain ⟨m,rfl,em⟩ := exists_word_length_eq_inversion_count P b w
  rw [← wordProd_append, ← el, ← em, ← List.length_append]
  exact inversion_count_le_word_length P b _

/-- Total additivity of the lengths suffices, even when individual
factors are arbitrary Weyl elements.

Blueprint: unitary_shimura.block_inversions
-/
theorem block_inversions (w v : ℕ → P.weylGroup) (h₀ : w 0 = 1) (n : ℕ)
    (hm : ∀ i < n, w (i+1) = v i * w i)
    (hl : (inversions P b (w n)).ncard =
      ∑ i ∈ Finset.range n, (inversions P b (v i)).ncard) :
    ∀ i < n, inversions P b (w i) ⊆ inversions P b (w (i+1)) := by
  have hle (m : ℕ) (h : m ≤ n) : (inversions P b (w m)).ncard ≤
      ∑ i ∈ Finset.range m, (inversions P b (v i)).ncard := by
    induction m with
    | zero => simp [h₀]
    | succ m ih =>
      rw [hm m h,Finset.sum_range_succ,add_comm]
      exact (inversion_subadditive P b _ _).trans
        (Nat.add_le_add_left (ih (Nat.le_of_succ_le h)) _)
  have he (m : ℕ) (h : m ≤ n) : (inversions P b (w m)).ncard =
      ∑ i ∈ Finset.range m, (inversions P b (v i)).ncard := by
    induction h using Nat.decreasingInduction with
    | self => exact hl
    | of_succ m h ih =>
      have h₁ := hle m h.le
      have h₂ := inversion_subadditive P b (v m) (w m)
      rw [hm m h,Finset.sum_range_succ] at ih
      omega
  intro i hi
  rw [hm i hi]
  apply inversion_subset_of_length_additive
  rw [← hm i hi,he _ hi,he _ hi.le,Finset.sum_range_succ,add_comm]

end Langlands.RealCoveringGroups.StandardIntegral

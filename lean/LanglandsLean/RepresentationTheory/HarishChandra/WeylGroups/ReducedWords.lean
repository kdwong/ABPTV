import TauCeti.LinearAlgebra.RootSystem.Inversions.StrongExchange
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! # Reduced expressions in finite Weyl groups

A word is reduced when its length is minimal among words with the same
product. The inversion-count induction constructs a word of exactly that
length. This is a constituent of task 11 in the fixed proof inventory.
-/

noncomputable section

open RootPairing TauCeti

namespace Langlands.RealCoveringGroups

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- A word has at least as many letters as the inversions of its product. -/
theorem inversion_count_le_word_length (l : List b.support) :
    (inversions P b (wordProd P b l)).ncard ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l i ih =>
    have h := ncard_inversions_mul_ofIdx P (wordProd P b l) b i.property
    simp only [wordProd_append, wordProd_cons, wordProd_nil, mul_one,
      List.length_append, List.length_singleton]
    omega

/-- Every Weyl element has a word whose length is its inversion count. -/
theorem exists_word_length_eq_inversion_count (w : P.weylGroup) :
    ∃ l : List b.support, wordProd P b l = w ∧ l.length = (inversions P b w).ncard := by
  suffices ∀ n (w : P.weylGroup), (inversions P b w).ncard = n →
      ∃ l : List b.support, wordProd P b l = w ∧ l.length = n from this _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hw
    by_cases hw1 : w = 1
    · subst w
      refine ⟨[], by simp, ?_⟩
      simpa using hw
    · obtain ⟨i, hi, hinv⟩ := exists_mem_support_mem_inversions_of_ne_one P b hw1
      let v := w * RootPairing.weylGroup.ofIdx P i
      have hcount : (inversions P b v).ncard + 1 = n :=
        (ncard_inversions_mul_ofIdx_of_mem P w b hi hinv).trans hw
      obtain ⟨l, hl, hlen⟩ := ih (inversions P b v).ncard (by omega) v rfl
      refine ⟨l ++ [⟨i, hi⟩], ?_, ?_⟩
      · simp only [wordProd_append, wordProd_cons, wordProd_nil, mul_one, hl, v]
        rw [mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, mul_one]
      · simp only [List.length_append, List.length_singleton, hlen]
        exact hcount

/-- The inversion-count word is a reduced expression in the usual sense. -/
theorem exists_reduced_weyl_word (w : P.weylGroup) :
    ∃ l : List b.support, wordProd P b l = w ∧
      ∀ l' : List b.support, wordProd P b l' = w → l.length ≤ l'.length := by
  obtain ⟨l, hl, hlen⟩ := exists_word_length_eq_inversion_count P b w
  refine ⟨l, hl, fun l' hl' ↦ ?_⟩
  rw [hlen, ← hl']
  exact inversion_count_le_word_length P b l'

/-- The inverse Weyl element has the same inversion count. -/
theorem inversion_count_inv_eq (w : P.weylGroup) :
    (inversions P b w⁻¹).ncard = (inversions P b w).ncard := by
  have hle (u : P.weylGroup) :
      (inversions P b u⁻¹).ncard ≤ (inversions P b u).ncard := by
    obtain ⟨l, hl, hlen⟩ := exists_word_length_eq_inversion_count P b u
    have h := inversion_count_le_word_length P b l.reverse
    simpa only [wordProd_reverse, hl, List.length_reverse, hlen] using h
  exact le_antisymm (hle w) (by simpa only [inv_inv] using hle w⁻¹)

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_reduced_weyl_word

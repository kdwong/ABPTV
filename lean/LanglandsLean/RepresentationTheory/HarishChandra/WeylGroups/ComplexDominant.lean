import TauCeti.LinearAlgebra.RootSystem.Inversions.StrongExchange
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! # Uniqueness in a closed chamber over the complex numbers -/

noncomputable section

open RootPairing TauCeti

namespace Langlands.HarishChandra

variable {ι X Y : Type*} [Finite ι]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {P : RootPairing ι ℂ X Y} [P.IsCrystallographic] [P.IsReduced] (B : P.Base)

set_option maxHeartbeats 800000 in
/-- A dominant complex conjugate of a real dominant weight equals it.

Blueprint: harish_chandra.complex_dominant
-/
theorem complex_dominant_eq (x : X) (w : P.weylGroup)
    (hx : ∀ i, B.IsPos i → ∃ a : ℝ, 0 ≤ a ∧ P.coroot' i x = (a : ℂ))
    (hw : ∀ i, B.IsPos i → 0 ≤ (P.coroot' i (w • x)).re) : w • x = x := by
  let := P.indexNeg
  suffices ∀ n (v : P.weylGroup), (inversions P B v).ncard = n →
      (∀ i, B.IsPos i → 0 ≤ (P.coroot' i (v • x)).re) → v • x = x from this _ w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv h
    by_cases he : v = 1
    · rw [he,one_smul]
    obtain ⟨i,hi,hv'⟩ := exists_mem_support_mem_inversions_of_ne_one P B he
    let k := P.weylGroupToPerm v i
    have hm := h (-k) ((Base.IsPos.neg_iff_not B k).mpr hv'.2)
    obtain ⟨a,ha,hx'⟩ := hx i hv'.1
    change 0 ≤ (P.coroot' (P.reflectionPerm k k) (v • x)).re at hm
    rw [P.coroot'_reflectionPerm_self,LinearMap.neg_apply,
      P.coroot'_weylGroupToPerm_smul,hx',Complex.neg_re,Complex.ofReal_re] at hm
    have hz : P.coroot' i x = 0 := hx'.trans (by rw [show a = 0 by linarith,Complex.ofReal_zero])
    let u := v * RootPairing.weylGroup.ofIdx P i
    have hu : (inversions P B u).ncard + 1 = n :=
      (ncard_inversions_mul_ofIdx_of_mem P v B hi hv').trans hv
    have hf : u • x = v • x := by
      unfold u
      rw [mul_smul,RootPairing.weylGroup.ofIdx_smul,RootPairing.Equiv.reflection_smul,
        P.reflection_apply,hz,zero_smul,sub_zero]
    rw [← hf]
    exact ih (inversions P B u).ncard (by omega) u rfl (by rw [hf];exact h)

end Langlands.HarishChandra

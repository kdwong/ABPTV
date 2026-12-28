import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.PositiveParameter

/-! # Strict Weyl inequalities for the ordinary exponents of a standard module -/

noncomputable section

open RootPairing TauCeti

namespace Langlands.RealCoveringGroups.IsParabolicallyPositive

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P : RootPairing ι ℝ X Y} {b : P.Base} {J : Set ι} {ξ : X}
  (h : IsParabolicallyPositive P b J (P.toLinearMap ξ)) {a : X →ₗ[ℝ] ℝ}
  (ha : ∀ i, b.IsPos i → 0 ≤ a (P.root i))
  (ha' : ∀ i ∈ b.support, i ∉ J → 0 < a (P.root i))
  {w : P.weylGroup}
  (hw : ∀ i ∈ inversions P b w, P.coroot i ∉ Submodule.span ℝ (P.coroot '' J))

include h hw

omit [Fintype ι] in
/-- A minimal coset representative carries every Levi simple root to a positive root.

Blueprint: unitary_shimura.weyl_exponent
-/
theorem weyl_preserves_levi_positivity (i : J) : b.IsPos (P.weylGroupToPerm w i) := by
  by_contra hn
  exact hw _ ⟨b.isPos_of_mem_support (h.1 i.property),hn⟩
    (Submodule.subset_span ⟨_,i.property,rfl⟩)

variable [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]
include ha ha'

/-- The maximum of the real parameter on the positive grading is strict
on every nonidentity minimal coset representative.

Blueprint: unitary_shimura.weyl_exponent
-/
theorem weyl_strict (hne : w ≠ 1) : a (w • ξ) < a ξ := by
  obtain ⟨l, rfl, hl⟩ := exists_word_length_eq_inversion_count P b w
  have hpos := h.factor l hl.symm hw
  have hne' : l ≠ [] := by
    rintro rfl
    exact hne rfl
  clear hne hw hl
  induction l with
  | nil => exact False.elim (hne' rfl)
  | cons i l ih =>
    let v := wordProd P b l
    have h₁ : 0 < P.coroot' i (v • ξ) := by
      have he := P.coroot'_weylGroupToPerm_smul v (P.weylGroupToPerm v⁻¹ i) ξ
      simp only [map_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at he
      rw [he]
      exact hpos (i,P.weylGroupToPerm v⁻¹ i) List.mem_cons_self
    rw [wordProd_cons, mul_smul]
    change a (P.reflection i (v • ξ)) < a ξ
    rw [P.reflection_apply, map_sub, map_smul a (P.coroot' i (v • ξ)) (P.root i), smul_eq_mul]
    by_cases hn : l = []
    · subst l
      have hi : (i : ι) ∉ J := by
        intro hi
        have hz : P.coroot' i (v • ξ) = 0 := by
          change P.coroot' i ((1 : P.weylGroup) • ξ) = 0
          rw [one_smul]
          exact h.2.1 _ hi
        exact h₁.ne' hz
      have hv : v • ξ = ξ := one_smul P.weylGroup ξ
      exact lt_of_lt_of_eq (sub_lt_self _ (mul_pos h₁ (ha' i i.property hi))) (congrArg a hv)
    · exact lt_of_le_of_lt (sub_le_self _ (mul_nonneg h₁.le
        (ha i (b.isPos_of_mem_support i.property))))
        (ih (fun f hf ↦ hpos f (List.mem_cons.mpr (Or.inr hf))) hn)

/-- The tempered correction is a nonnegative combination of Levi simple
roots. Further positive root contributions can only decrease the weight.

Blueprint: unitary_shimura.weyl_exponent
-/
theorem jacquet_weight (c : J → ℝ) (hc : ∀ i, 0 ≤ c i)
    [Fintype J] {d : ℝ} (hd : 0 ≤ d) (hne : w ≠ 1 ∨ 0 < d) :
    a (w • ξ) - a ξ - (∑ i : J, c i * a (P.root (P.weylGroupToPerm w i))) - d < 0 := by
  have hs : 0 ≤ ∑ i : J, c i * a (P.root (P.weylGroupToPerm w i)) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (ha _ (h.weyl_preserves_levi_positivity hw i))
  by_cases he : w = 1
  · rw [he] at hs
    rw [he, one_smul, sub_self]
    exact sub_neg.mpr (lt_of_le_of_lt (sub_nonpos.mpr hs) (hne.resolve_left (not_not.mpr he)))
  · have hh := sub_neg.mpr (h.weyl_strict ha ha' hw he)
    exact lt_of_le_of_lt ((sub_le_self _ hd).trans (sub_le_self _ hs)) hh

end Langlands.RealCoveringGroups.IsParabolicallyPositive

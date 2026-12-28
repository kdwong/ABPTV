import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylExponent

/-! # Products of the Weyl representatives for induction in stages -/

noncomputable section

open RootPairing TauCeti

namespace Langlands.RealCoveringGroups.IsParabolicallyPositive

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P : RootPairing ι ℝ X Y} {b : P.Base} {J R : Set ι} {ξ : X} {x : X →ₗ[ℝ] ℝ}
  (h : IsParabolicallyPositive P b J (P.toLinearMap ξ))
  (hx : ∀ i, b.IsPos i → 0 ≤ x (P.root i))
  (hx' : ∀ i ∈ b.support, i ∉ J → 0 < x (P.root i))
  {w v : P.weylGroup}
  (hw : ∀ i ∈ R, b.IsPos (P.weylGroupToPerm w i))
  (hv : ∀ i, b.IsPos i → P.coroot i ∈ Submodule.span ℝ (P.coroot '' J) →
    P.weylGroupToPerm v i ∈ R)

include hw hv

/-- Minimality relative to the original Levi.

Blueprint: unitary_shimura.stage_exponent
-/
theorem stage_minimal : ∀ i ∈ inversions P b (w*v),
    P.coroot i ∉ Submodule.span ℝ (P.coroot '' J) := by
  rintro i ⟨hi,hn⟩ he
  apply hn
  rw [map_mul, Equiv.Perm.mul_apply]
  exact hw _ (hv i hi he)

variable [Fintype ι] [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]
  [Fintype J] [Fintype R]

include h hx hx'

/-- Strict decrease survives transport of the inner transverse degrees
by the outer Weyl representative.

Blueprint: unitary_shimura.stage_exponent
-/
theorem stage_weight (hinv : v ≠ 1 → ∃ i ∈ R, ¬b.IsPos (P.weylGroupToPerm v⁻¹ i))
    (c : J → ℝ) (d : R → ℝ) {e : ℝ}
    (hc : ∀ j, 0 ≤ c j) (hd : ∀ i, 0 ≤ d i) (he : 0 ≤ e)
    (ht : v = 1 → ∃ i : R, 0 < d i ∧ 0 < x (P.root i)) :
    x ((w*v) • ξ) - x ξ -
      (∑ j : J, c j * x (P.root (P.weylGroupToPerm (w*v) j))) -
      (∑ i : R, d i * x (P.root (P.weylGroupToPerm w i))) - e < 0 := by
  have hs (i : R) : 0 ≤ d i * x (P.root (P.weylGroupToPerm w i)) :=
    mul_nonneg (hd i) (hx _ (hw _ i.property))
  apply lt_of_le_of_lt (sub_le_self _ he)
  refine h.jacquet_weight hx hx' (stage_minimal hw hv) c hc
    (Finset.sum_nonneg fun i _ ↦ hs i) (or_iff_not_imp_left.mpr fun hn ↦ ?_)
  have heq : w = v⁻¹ := eq_inv_of_mul_eq_one_left (not_not.mp hn)
  have hv' : v = 1 := by
    by_contra hn'
    obtain ⟨i,hi,hi'⟩ := hinv hn'
    exact hi' (heq ▸ hw i hi)
  obtain ⟨i,hi,hx₀⟩ := ht hv'
  apply Finset.sum_pos' (fun j _ ↦ hs j)
  refine ⟨i, Finset.mem_univ _, mul_pos hi ?_⟩
  simpa only [heq, hv', inv_one, map_one, Equiv.Perm.one_apply] using hx₀

end Langlands.RealCoveringGroups.IsParabolicallyPositive

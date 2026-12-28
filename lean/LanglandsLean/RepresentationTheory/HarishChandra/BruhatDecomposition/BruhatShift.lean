import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedHalfSum

/-! # Modular shifts and transverse degrees of Bruhat pieces -/

noncomputable section

open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P : RootPairing ι ℝ X Y} [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]
  {b : P.Base} {J : Set ι} {ξ ρM : X} {x : Dual ℝ X} {m : ι → ℝ}
  (hξ : IsParabolicallyPositive P b J (P.toLinearMap ξ))
  (hx : IsParabolicallyPositive P.flip b.flip J x)
  (hm : ∀ (v : P.weylGroup) i, m (P.weylGroupToPerm v i) = m i)

include hξ hx hm

/-- A weight before cancellation of the induced and inverted
root contributions is strictly below the extreme exponent.

Blueprint: unitary_shimura.bruhat_shift
-/
theorem bruhat_shift {μ : ℂ} {w : P.weylGroup}
    (hw : ∀ i ∈ inversions P b w, P.coroot i ∉ Submodule.span ℝ (P.coroot '' J))
    (hμ : μ.re ≤ -x (w • ρM))
    (β : ι → ℕ) (hp : ∀ i, β i ≠ 0 → b.IsPos i)
    (hn : w ≠ 1 ∨ ∃ i, β i ≠ 0 ∧ P.root i ∉ Submodule.span ℝ (P.root '' J)) :
    μ.re + x (w • (ξ - (restrictedHalfSum P b m - ρM))) - x (inversionShift P b m w) -
      (∑ i, (β i : ℝ) * x (P.root i)) < x ξ - x (restrictedHalfSum P b m) := by
  have h₁ (i) (hi : b.IsPos i) : 0 ≤ x (P.root i) :=
    hx.nonneg ((Base.isPos_flip_iff P b i).mpr hi)
  have h₂ (i) (hi : i ∈ b.support) (hj : i ∉ J) : 0 < x (P.root i) :=
    hx.2.2 i hi hj
  have hβ (i) : 0 ≤ (β i : ℝ) * x (P.root i) := by
    by_cases h : β i = 0
    · simp only [h,Nat.cast_zero,zero_mul,le_refl]
    exact mul_nonneg (Nat.cast_nonneg _) (h₁ i (hp i h))
  have hs : x (w • ξ) - (∑ i, (β i : ℝ) * x (P.root i)) < x ξ := by
    by_cases h : w = 1
    · obtain ⟨i,hi,hj⟩ := hn.resolve_left (not_not.mpr h)
      have he : 0 < x (P.root i) :=
        hx.outside ((Base.isPos_flip_iff P b i).mpr (hp i hi)) hj
      rw [h,one_smul]
      exact sub_lt_self _ (Finset.sum_pos' (fun i _ ↦ hβ i)
        ⟨i,Finset.mem_univ _,mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)) he⟩)
    exact lt_of_le_of_lt (sub_le_self _ (Finset.sum_nonneg fun i _ ↦ hβ i))
      (hξ.weyl_strict h₁ h₂ hw h)
  rw [← restrictedHalfSum_sub P b m hm w,smul_sub,smul_sub,map_sub,map_sub,map_sub]
  linarith

end Langlands.RealCoveringGroups

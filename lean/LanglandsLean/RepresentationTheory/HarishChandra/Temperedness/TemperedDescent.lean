import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedExponents
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SplitVariables

/-! # A strict inequality for nontrivial minimal representatives -/

noncomputable section

open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups

open HarishChandra.Jacquet StandardIntegral

variable {ι X Y E : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup E] [Module ℂ E]
  {P : RootPairing ι ℝ X Y} [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]
  {b : P.Base} {J : Set ι} [Fintype J]
  {ξ ρM : X} {H : Dual ℝ X → End ℂ E} {N : Set (End ℂ E)}

local notation "D" => (Dual ℝ X × Dual ℝ X)

set_option maxHeartbeats 1140000 in
/-- The nonnegative Levi correction increases the ordinary exponent
after any nontrivial minimal transport.

Blueprint: unitary_shimura.tempered_descent
-/
theorem HasTemperedExponents.ordinary_descent (ht : HasTemperedExponents P J ρM H N)
    (hξ : IsParabolicallyPositive P b J (P.toLinearMap ξ))
    {x : Dual ℝ X} (hx : IsParabolicallyPositive P.flip b.flip J x)
    {r d : Dual ℝ X → ℂ} (hd : ∀ y, (d y - r y).re = -y ξ - y ρM)
    (C : D → ℂ) {f : Dual ℂ E} (hf : f ≠ 0)
    (hn : ∀ v ∈ power N 1, f v = 0)
    (he : ∀ y v, f (H y v) = (C (y,0) + r y - d y) • f v)
    {w : P.weylGroup}
    (hw : ∀ i ∈ inversions P b w, P.coroot i ∉ Submodule.span ℝ (P.coroot '' J))
    (hne : w ≠ 1) : (C (x,0)).re < (C (splitPull P w (x,0))).re := by
  obtain ⟨a,ha,he'⟩ := ht _ f hf hn he
  have hC (y : Dual ℝ X) :
      (C (y,0)).re = -y ξ + ∑ i : J, a i * y (P.root i) := by
    have h := he' y
    have h' := hd y
    simp only [Complex.sub_re,Complex.add_re] at h h'
    linarith
  have h₁ (i) (hi : b.IsPos i) : 0 ≤ x (P.root i) :=
    hx.nonneg ((Base.isPos_flip_iff P b i).mpr hi)
  have h₂ (i) (hi : i ∈ b.support) (hj : i ∉ J) : 0 < x (P.root i) :=
    hx.2.2 i hi hj
  have h₃ (i : J) : x (P.root i) = 0 := hx.2.1 _ i.property
  let y := x.comp (P.weylGroupRootRep w)
  have hu (i : J) : 0 ≤ y (P.root i) := by
    change 0 ≤ x (w • P.root i)
    rw [P.weylGroup_apply_root]
    exact h₁ _ (hξ.weyl_preserves_levi_positivity hw i)
  have hh : splitPull P w (x,0) = (y,0) := by
    unfold splitPull
    rw [LinearMap.zero_comp]
  rw [hh,hC,hC]
  simp only [h₃,mul_zero,Finset.sum_const_zero,add_zero]
  exact lt_of_lt_of_le (neg_lt_neg (hξ.weyl_strict h₁ h₂ hw hne))
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (hu i)))

end Langlands.RealCoveringGroups

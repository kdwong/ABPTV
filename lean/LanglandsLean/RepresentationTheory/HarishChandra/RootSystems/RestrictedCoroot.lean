import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedHalfSum

/-! # The determinant character on simple coroots -/

noncomputable section

open scoped Classical
open RootPairing TauCeti

namespace Langlands.RealCoveringGroups

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsCrystallographic] [P.IsReduced] (b : P.Base) (m : ι → ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- The simple coroot coordinate, including doubled roots with weight two.

Blueprint: unitary_shimura.restricted_coroot
-/
theorem restrictedHalfSum_coroot
    (hm : ∀ (v : P.weylGroup) i, m (P.weylGroupToPerm v i) = m i)
    (i : ι) (hi : i ∈ b.support) :
    P.coroot' i (restrictedHalfSum P b m) = m i := by
  let w := RootPairing.weylGroup.ofIdx P i
  let ρ := restrictedHalfSum P b m
  have he : ρ - P.reflection i ρ = m i • P.root i := by
    refine (restrictedHalfSum_sub P b m hm w).trans ?_
    unfold inversionShift w
    rw [RootPairing.weylGroup.ofIdx_inv_eq,Finset.sum_eq_single i]
    · have hneg : ¬b.IsPos (P.reflectionPerm i i) := by
        let := P.indexNeg
        change ¬ 0 < b.height (-i)
        rw [b.height_reflectionPerm_self,b.height_one_of_mem_support hi]
        norm_num
      exact if_pos ⟨b.isPos_of_mem_support hi,hneg⟩
    · intro j hj hji
      exact if_neg fun h ↦ h.2 (h.1.reflectionPerm hi hji)
    · simp
  rw [P.reflection_apply,sub_sub_cancel] at he
  exact smul_left_injective ℝ (P.ne_zero i) he

set_option maxHeartbeats 760000 in
/-- A list of root vectors grouped by its indivisible roots gives twice the simple multiplicity.

Blueprint: unitary_shimura.restricted_coroot
-/
theorem restricted_trace
    (hm : ∀ (v : P.weylGroup) i, m (P.weylGroupToPerm v i) = m i)
    (i : ι) (hi : i ∈ b.support) {D : Type*} [Fintype D] (α : D → ι) (c : D → ℝ)
    (hc : ∀ k, (∑ j, if α j = k then c j else 0) = if b.IsPos k then m k else 0) :
    ∑ j, c j * P.coroot' i (P.root (α j)) = 2 * m i := by
  have he : ∑ j, c j • P.root (α j) = (2 : ℝ) • restrictedHalfSum P b m := by
    unfold restrictedHalfSum
    rw [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
    calc
      _ = ∑ j, ∑ k, (if α j = k then c j else 0) • P.root k := by simp
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_smul,hc]
        split <;> simp
  have h := congrArg (P.coroot' i) he
  simpa only [map_sum,map_smul,smul_eq_mul,restrictedHalfSum_coroot P b m hm i hi] using h

end Langlands.RealCoveringGroups

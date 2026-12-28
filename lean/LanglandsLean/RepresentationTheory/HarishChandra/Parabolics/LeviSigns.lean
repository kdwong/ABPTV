import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylLeviChamber

/-! # The positive roots in the Levi -/

noncomputable section

open RootPairing TauCeti

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P : RootPairing ι ℝ X Y} [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] [P.flip.IsReduced] {b : P.Base} {J : Set ι} {ξ : X}
  (hξ : IsParabolicallyPositive P b J (P.toLinearMap ξ))

include hξ

omit [P.IsRootSystem] in
/-- Vanishing extends from the Levi simple roots to all Levi roots.

Blueprint: unitary_shimura.levi_signs
-/
theorem levi_zero {i : ι} (hi : b.IsPos i) (hz : P.toLinearMap ξ (P.coroot i) = 0)
    {y : X} (hy : y ∈ leviSpace P J) : P.toLinearMap y (P.coroot i) = 0 := by
  have hl : Submodule.span ℝ (P.coroot '' J) ≤ LinearMap.ker (P.toLinearMap y) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact (mem_leviSpace _ _ _).mp hy j hj
  exact hl ((hξ.zero_iff hi).mp hz)

/-- Admissible Weyl elements preserve the Levi positive system.

Blueprint: unitary_shimura.levi_signs
-/
theorem levi_positive (w : P.weylGroup) (hw : ∀ i ∈ J, P.weylGroupToPerm w i ∈ b.support)
    {i : ι} (hi : b.IsPos i) (hz : P.toLinearMap ξ (P.coroot i) = 0) :
    b.IsPos (P.weylGroupToPerm w i) := by
  obtain ⟨δ,hδ⟩ := exists_weight_with_simple_coroot_values P b (fun _ ↦ 1)
  have hd : IsParabolicallyPositive P b ∅ (P.toLinearMap δ) :=
    ⟨Set.empty_subset _,by simp,fun j hj _ ↦ show 0 < P.toLinearMap δ (P.coroot j) from zero_lt_one.trans_eq (hδ ⟨j,hj⟩).symm⟩
  have hp : 0 < P.toLinearMap δ (P.coroot i) := by
    apply hd.outside hi
    simp only [Set.image_empty,Submodule.span_empty,Submodule.mem_bot]
    intro h
    have h' := P.root_coroot_eq_pairing i i
    rw [h,map_zero,P.pairing_same] at h'
    norm_num at h'
  have he (j : ι) : P.toLinearMap δ (P.coroot (P.weylGroupToPerm w j)) =
      P.toLinearMap (w⁻¹ • δ) (P.coroot j) := by
    have h := P.coroot'_weylGroupToPerm_smul w j (w⁻¹ • δ)
    rw [smul_inv_smul] at h
    exact h
  have hl : w⁻¹ • δ - δ ∈ leviSpace P J := by
    refine (mem_leviSpace _ _ _).mpr fun j hj ↦ ?_
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero,← he]
    exact (hδ ⟨_,hw j hj⟩).trans (hδ ⟨_,hξ.1 hj⟩).symm
  have hm := levi_zero hξ hi hz hl
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at hm
  apply isPos_of_positive_dominant_coroot_pairing P b δ (fun j ↦ hd.simple j j.property)
  rwa [he,hm]

end Langlands.RealCoveringGroups.StandardIntegral

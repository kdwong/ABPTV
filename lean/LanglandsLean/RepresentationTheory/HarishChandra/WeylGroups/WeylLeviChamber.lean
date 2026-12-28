import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RelativeLongElement
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.PositiveParameter
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CorootCoordinates

/-! # The split parameter space of a Levi and its Weyl chambers -/

noncomputable section

open RootPairing TauCeti

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) (J : Set ι)

/-- The common kernel of the coroots of the Levi simple system.

Blueprint: unitary_shimura.weyl_levi_chamber
-/
def leviSpace : Submodule ℝ X :=
  ⨅ i : J, (P.coroot' i).ker

omit [Fintype ι] in
/-- Membership amounts to vanishing on all coroots in the specified set.

Blueprint: unitary_shimura.weyl_levi_chamber
-/
theorem mem_leviSpace (x : X) :
    x ∈ leviSpace P J ↔ ∀ i ∈ J, P.toLinearMap x (P.coroot i) = 0 := by
  rw [leviSpace,Submodule.mem_iInf]
  exact ⟨fun h i hi ↦ h ⟨i,hi⟩,fun h i ↦ h i i.property⟩

variable [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]
  (b : P.Base)

/-- A Weyl element carrying the Levi simple roots to simple roots
determines a point off the relative walls.

Blueprint: unitary_shimura.weyl_levi_chamber
-/
theorem weyl_chamber_point (ξ : X) (hξ : ξ ∈ leviSpace P J)
    (w : P.weylGroup) (hw : ∀ i ∈ J, P.weylGroupToPerm w i ∈ b.support) :
    ∃ y : leviSpace P J, ∀ i, 0 < P.toLinearMap ξ (P.coroot i) →
      P.toLinearMap y.val (P.coroot i) ≠ 0 ∧
        (P.toLinearMap y.val (P.coroot i) < 0 ↔ ¬ b.IsPos (P.weylGroupToPerm w i)) := by
  let := P.indexNeg
  obtain ⟨δ,hδ⟩ := exists_weight_with_simple_coroot_values P b
    (fun i ↦ |P.toLinearMap (w • ξ) (P.coroot i)|)
  have h₁ (j : b.support) : 0 ≤ P.toLinearMap (δ - w • ξ) (P.coroot j) := by
    rw [map_sub,LinearMap.sub_apply,hδ]
    exact sub_nonneg.mpr (le_abs_self _)
  have h₂ (j : b.support) : 0 ≤ P.toLinearMap (δ + w • ξ) (P.coroot j) := by
    rw [map_add,LinearMap.add_apply,hδ]
    exact neg_le_iff_add_nonneg.mp (neg_le_abs _)
  have h₃ (i : ι) : P.toLinearMap (w • ξ) (P.coroot (P.weylGroupToPerm w i)) =
      P.toLinearMap ξ (P.coroot i) := P.coroot'_weylGroupToPerm_smul w i ξ
  have h₄ (i : ι) : P.toLinearMap δ (P.coroot (P.weylGroupToPerm w i)) =
      P.toLinearMap (w⁻¹ • δ) (P.coroot i) := by
    have he := P.coroot'_weylGroupToPerm_smul w i (w⁻¹ • δ)
    rw [smul_inv_smul] at he
    exact he
  have hy : w⁻¹ • δ ∈ leviSpace P J := by
    refine (mem_leviSpace _ _ _).mpr fun i hi ↦ ?_
    rw [← h₄]
    exact (hδ ⟨_,hw i hi⟩).trans (by
      dsimp only
      rw [h₃,(mem_leviSpace _ _ _).mp hξ i hi,abs_zero])
  refine ⟨⟨_,hy⟩,fun i hi ↦ ?_⟩
  dsimp only
  by_cases hp : b.IsPos (P.weylGroupToPerm w i)
  · have he := nonneg_coroot_pairing_of_positive P b _ h₁ hp
    rw [map_sub,LinearMap.sub_apply,h₃,h₄] at he
    have hpos := hi.trans_le (sub_nonneg.mp he)
    exact ⟨hpos.ne',iff_of_false (not_lt_of_ge hpos.le) (not_not.mpr hp)⟩
  · have hm := (RootPairing.Base.IsPos.neg_iff_not b _).mpr hp
    have he := nonneg_coroot_pairing_of_positive P b _ h₂ hm
    let j := P.weylGroupToPerm w i
    have hneg : P.coroot (-j) = -P.coroot j :=
      (P.coroot_reflectionPerm _ _).trans (P.coreflection_apply_self _)
    rw [hneg,map_neg,map_add,LinearMap.add_apply] at he
    unfold j at he
    rw [h₃,h₄] at he
    have hn : P.toLinearMap (w⁻¹ • δ) (P.coroot i) < 0 := by linarith
    exact ⟨hn.ne,iff_of_true hn hp⟩

end Langlands.RealCoveringGroups.StandardIntegral

import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SimpleLeviTransport
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LeviSigns
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylSigns

/-! # The Weyl parametrization of the chambers of a fixed Levi -/

noncomputable section

open RootPairing TauCeti

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P : RootPairing ι ℝ X Y} [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] [P.flip.IsReduced] {b : P.Base} {J : Set ι} {ξ : X}
  (hξ : IsParabolicallyPositive P b J (P.toLinearMap ξ))

include hξ

/-- Every relative chamber is obtained from an admissible Weyl element.

Blueprint: unitary_shimura.weyl_chambers
-/
theorem weyl_of_chamber (Q : RelativeChamber P J ξ) :
    ∃ w, IsWeylChamber P J ξ b w Q := by
  obtain ⟨y,_,hQ⟩ := Q.property
  obtain ⟨w,hd,hs⟩ := shortest_dominant P b y.val
  have hw (i) (hi : i ∈ J) : P.weylGroupToPerm w i ∈ b.support :=
    transports_simple_zero P b y.val w hd hs (hξ.1 hi) ((mem_leviSpace _ _ _).mp y.property i hi)
  refine ⟨w,hw,fun i hi t he ↦ ?_⟩
  have hp := isPos_of_positive_dominant_coroot_pairing P b ξ
    (fun j ↦ hξ.simple j j.property) i hi
  rw [hQ]
  change t.val y < 0 ↔ _
  rw [← he,(relative_wall_sign P J ξ hi y).2,mem_inversions,hs i hp,and_iff_right hp]

/-- Inversions outside the Levi suffice because the Levi roots retain
their signs.

Blueprint: unitary_shimura.weyl_chambers
-/
theorem weyl_unique {w v : P.weylGroup} {Q : RelativeChamber P J ξ}
    (h : IsWeylChamber P J ξ b w Q) (h' : IsWeylChamber P J ξ b v Q) : w = v := by
  apply weyl_eq_of_signs P b
  intro i hi
  rcases (hξ.nonneg hi).eq_or_lt with hz|hp
  · exact iff_of_true (levi_positive hξ w h.1 hi hz.symm)
      (levi_positive hξ v h'.1 hi hz.symm)
  have hm : relativeForm P J ξ i ∈ relativeWalls P J ξ :=
    (mem_relativeWalls _ _ _ _).mpr ⟨i,hp,rfl⟩
  have he := (h.2 i hp ⟨_,hm⟩ rfl).symm.trans (h'.2 i hp ⟨_,hm⟩ rfl)
  rw [mem_inversions,mem_inversions,and_iff_right hi,and_iff_right hi] at he
  exact not_iff_not.mp he

/-- The bijection for a positive parameter of an arbitrary standard Levi.

Blueprint: unitary_shimura.weyl_chambers
-/
def weylChambers (hξ : IsParabolicallyPositive P b J (P.toLinearMap ξ)) :
    {w : P.weylGroup // ∀ i ∈ J, P.weylGroupToPerm w i ∈ b.support} ≃
      RelativeChamber P J ξ where
  toFun w := (weyl_signs hξ w.val w.property).choose
  invFun Q := ⟨(weyl_of_chamber hξ Q).choose,(weyl_of_chamber hξ Q).choose_spec.1⟩
  left_inv w := Subtype.ext (weyl_unique hξ (weyl_of_chamber hξ _).choose_spec
    (weyl_signs hξ w.val w.property).choose_spec)
  right_inv Q := chamber_unique
    (weyl_signs hξ _ (weyl_of_chamber hξ Q).choose_spec.1).choose_spec (weyl_of_chamber hξ Q).choose_spec

/-- The signs of the corresponding chamber.

Blueprint: unitary_shimura.weyl_chambers
-/
theorem weylChambers_spec (w : P.weylGroup) (hw : ∀ i ∈ J, P.weylGroupToPerm w i ∈ b.support) :
    IsWeylChamber P J ξ b w (weylChambers hξ ⟨w,hw⟩) :=
  (weyl_signs hξ w hw).choose_spec

end Langlands.RealCoveringGroups.StandardIntegral

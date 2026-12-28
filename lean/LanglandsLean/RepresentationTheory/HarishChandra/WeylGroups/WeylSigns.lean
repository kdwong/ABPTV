import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RelativeWalls
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RelativeChambers

/-! # Weyl elements and sign chambers -/

noncomputable section

open RootPairing TauCeti

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) (J : Set ι) (ξ : X)

/-- A chamber for the distinct walls on the Levi parameter space.

Blueprint: unitary_shimura.weyl_signs
-/
abbrev RelativeChamber :=
  SignChamber (fun t : ↥(relativeWalls P J ξ) ↦ t.val)

variable [P.IsCrystallographic] (b : P.Base)

/-- A standard Levi is transported to a standard Levi and exactly the
inverted roots give the walls of this chamber relative to the initial one.

Blueprint: unitary_shimura.weyl_signs
-/
def IsWeylChamber (w : P.weylGroup) (Q : RelativeChamber P J ξ) : Prop :=
  (∀ i ∈ J, P.weylGroupToPerm w i ∈ b.support) ∧
  ∀ i, 0 < P.toLinearMap ξ (P.coroot i) → ∀ t : ↥(relativeWalls P J ξ),
    relativeForm P J ξ i = t.val → (t ∈ Q.val ↔ i ∈ inversions P b w)

variable {P J ξ b}

variable [P.IsRootSystem] [P.IsReduced] [P.flip.IsReduced]

/-- Existence of a chamber with the specified Weyl signs.

Blueprint: unitary_shimura.weyl_signs
-/
theorem weyl_signs (hξ : IsParabolicallyPositive P b J (P.toLinearMap ξ))
    (w : P.weylGroup) (hw : ∀ i ∈ J, P.weylGroupToPerm w i ∈ b.support) :
    ∃ Q, IsWeylChamber P J ξ b w Q := by
  obtain ⟨y,hy⟩ := weyl_chamber_point P J b ξ ((mem_leviSpace _ _ _).mpr hξ.2.1) w hw
  have hreg (t : ↥(relativeWalls P J ξ)) : t.val y ≠ 0 := by
    obtain ⟨i,hi,he⟩ := (mem_relativeWalls _ _ _ _).mp t.property
    rw [← he]
    exact (relative_wall_sign P J ξ hi y).1.mpr (hy i hi).1
  obtain ⟨Q,hQ⟩ := SignChamber.of_regular (γ := fun t : ↥(relativeWalls P J ξ) ↦ t.val) y hreg
  refine ⟨Q,hw,fun i hi t he ↦ ?_⟩
  have hp := isPos_of_positive_dominant_coroot_pairing P b ξ
    (fun j ↦ hξ.simple j j.property) i hi
  rw [hQ,← he,(relative_wall_sign P J ξ hi y).2,(hy i hi).2,mem_inversions,and_iff_right hp]

omit [P.IsCrystallographic] [P.IsRootSystem] [P.IsReduced] [P.flip.IsReduced] in
/-- The signs determine the chamber, even for proportional restricted roots.

Blueprint: unitary_shimura.weyl_signs
-/
theorem chamber_unique {w : P.weylGroup} {Q R : RelativeChamber P J ξ}
    (h : IsWeylChamber P J ξ b w Q) (h' : IsWeylChamber P J ξ b w R) : Q = R := by
  refine Subtype.ext (Finset.ext fun t ↦ ?_)
  obtain ⟨i,hi,he⟩ := (mem_relativeWalls _ _ _ _).mp t.property
  exact (h.2 i hi t he).trans (h'.2 i hi t he).symm

end Langlands.RealCoveringGroups.StandardIntegral

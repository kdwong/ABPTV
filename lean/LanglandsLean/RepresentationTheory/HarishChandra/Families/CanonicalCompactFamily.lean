import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IsCompactFamily

/-! # The algebraic induction as a constant compact family -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K p l g E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [AddCommGroup E] [Module ℂ E] {τ : Representation ℂ H E}
  {d : l →ₗ⁅ℂ⁆ End ℂ E} {ν : LieCharacter ℂ l} (A : Splitting e p)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "I" => (induction A.r ν τ d P e.i A.j)

set_option maxHeartbeats 1700000 in
/-- The right adjoint itself satisfies the constant compact family conditions.

Blueprint: harish_chandra.canonical_compact_family
-/
theorem Splitting.canonical_family
    [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
    [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
    (hτ : IsGKModule Q τ d) (hν : ∀ k Y, ν (Q.adjoint k Y) = ν Y)
    (hν₀ : ∀ Z, ν (Q.embedding Z) = 0) :
    IsCompactFamily P A.j A.r (fun _ : Unit ↦ ν) (fun _ ↦ d)
      (fun _ ↦ (I).differential) (compact_evaluation P e.i A.j A.r ν τ d) := by
  refine ⟨fun _ ↦ (I).compatible,fun _ ↦ compact_evaluation_lie P e.i A.j A.r ν τ d,
    compact_evaluation_separates P e.i A.j A.r ν τ d A.sum,
    compact_values P e.i A.j A.r ν τ d hτ e.pull e.point A.sum ?_ ?_⟩
  · intro Y Z hy
    obtain ⟨U,rfl,rfl⟩ := A.intersection Y Z hy
    exact ⟨U,A.rt _,by rw [A.rt,hν₀,A.halfTrace_compact,add_zero],e.tangent U⟩
  intro k Y
  obtain ⟨W,hw,hs⟩ := A.stable k Y
  exact ⟨W,hw,hs,by rw [hs,hν,A.halfTrace_invariant k Y W hw]⟩

end Langlands.HarishChandra.Parabolic

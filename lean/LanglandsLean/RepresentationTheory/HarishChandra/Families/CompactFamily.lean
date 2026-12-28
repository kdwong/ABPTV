import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactValues
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactFrobenius
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicCharacters

/-! # Simultaneous realization of normalized inductions on compact sections -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

variable {Ω H K p l g E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  (A : Splitting e p)
  (ν : Ω → LieCharacter ℂ l) {τ : Representation ℂ H E} (d : Ω → l →ₗ⁅ℂ⁆ Module.End ℂ E)

set_option quotPrecheck false
local notation "C" => (CompactInduction.space P.group e.i τ).toSubmodule
local notation "R₀" => (CompactInduction.space P.group e.i τ).toRepresentation
local notation "ev" => (CompactInduction.evaluation P.group e.i τ)
local notation "hr" => (CompactInduction.rational P.group e.i τ)

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The entire family has one compact space and one evaluation at the identity.

Blueprint: harish_chandra.compact_family
-/
theorem Splitting.compact_family
    (hτ : ∀ z, IsGKModule Q τ (d z))
    (hν : ∀ z h Y, ν z (Q.adjoint h Y) = ν z Y) (hν₀ : ∀ z U, ν z (Q.embedding U) = 0) :
    ∃ σ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ C, (∀ z, IsGKModule P R₀ (σ z)) ∧
      (∀ z Y v, ev (σ z (A.j Y) v) = action A.r (ν z) (d z) Y (ev v)) ∧
      ∀ z, ∃ α : Representation.Equiv (joint R₀ (σ z))
        (induction A.r (ν z) τ (d z) P e.i A.j).obj.ρ,
        ∀ v, compact_evaluation P e.i A.j A.r (ν z) τ (d z) (α v) = ev v := by
  have h (z : Ω) : ∃ σ : g →ₗ⁅ℂ⁆ Module.End ℂ C, IsGKModule P R₀ σ ∧
      ∀ Y v, ev (σ (A.j Y) v) = action A.r (ν z) (d z) Y (ev v) := by
    refine (CompactInduction.existsUnique_action P e.i τ A.j
      (action A.r (ν z) (d z)) A.sum ?_ ?_).exists
    · intro Y Z hy
      obtain ⟨U,rfl,rfl⟩ := A.intersection Y Z hy
      exact normalized_agreement e.i (hτ z) A.r (ν z) e.pull e.point hr ev _ _ U
        (A.rt _) (by rw [A.rt,hν₀,A.halfTrace_compact,add_zero]) (e.tangent U)
    · intro k Y
      obtain ⟨W,hw,hs⟩ := A.stable k Y
      exact ⟨W,hw,normalized_covariance (hτ z) A.r (ν z) k Y W hs
        (by rw [hs,hν,A.halfTrace_invariant k Y W hw])⟩
  choose σ hσ he using h
  refine ⟨σ,hσ,he,fun z ↦ ?_⟩
  exact equivalence_of_compact A.j A.r (ν z) (d z) A.sum (hσ z) ev (he z)
    (CompactInduction.separates P.group e.i τ) (CompactInduction.exists_section P.group e.i τ)

end Langlands.HarishChandra.Parabolic

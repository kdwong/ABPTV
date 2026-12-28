import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradingCharacter
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteGenerationEquiv
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.NonzeroContragredient

/-! # Existence of a long intertwiner for normalized algebraic induction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

variable {H K p q l g E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  (A : Splitting e q) (B : Splitting e p)
  (ν : LieCharacter ℂ l) {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]
  {a : l}

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "O" => (induction B.r ν τ d P e.i B.j)
local notation "X₊" => (joint (I).compact (I).differential)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include hτ

set_option maxHeartbeats 2700000 in
/-- At an arbitrary parameter, finite generation of the source suffices
for existence between the two normalized right adjoints.

Blueprint: harish_chandra.opposite_induction
-/
theorem opposite_induction (ho : Opposite A B a)
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ)
    (hk : ∀ Z, killingForm ℂ g (e.b a) (P.embedding Z) = 0)
    (hs : ∀ k, (∀ X, killingForm ℂ g (e.b a) (P.adjoint k X) =
      killingForm ℂ g (e.b a) X) → ∃ h, k = e.i h)
    (hθ : ∃ s : Submodule ℂ g, (∀ X, ∃ Z Y, Y ∈ s ∧ X = P.embedding Z + Y) ∧
      ∀ Y ∈ s, ∀ X ∈ s, ∃ Z, ⁅Y,X⁆ = P.embedding Z)
    (hg : IsFinitelyGeneratedLieAction (I).differential) :
    ∃ T : IntertwiningMap X₊ (O).obj.ρ, T ≠ 0 := by
  obtain ⟨μ,rfl,L,hi,he⟩ := ho.exists_grading_line ν hν hν₀ hk hs hθ
  obtain ⟨σ,h⟩ := A.exists_compact_family μ (fun _ ↦ d) (fun _ ↦ hτ) hi he
  obtain ⟨δ,h'⟩ := B.exists_compact_family μ (fun _ ↦ d) (fun _ ↦ hτ) hi he
  obtain ⟨α,_⟩ := h.equiv A.sum 0
  obtain ⟨β,_⟩ := h'.equiv B.sum 0
  have hα : Nonempty (Representation.Equiv (joint (CompactInduction.space P.group e.i τ).toRepresentation (σ 0))
      (joint (induction A.r (μ 0) τ d P e.i A.j).compact
        (induction A.r (μ 0) τ d P e.i A.j).differential)) := by
    rw [GK.joint_eq]
    exact ⟨α⟩
  obtain ⟨u⟩ := hα
  have hg' := finite_generation_equiv u.symm hg
  obtain ⟨T,hn,_⟩ := IsCompactFamily.opposite_line L ho h h' hτ had hg'
  exact ⟨_,transport_nonzero u β one_ne_zero hn⟩

end Langlands.HarishChandra.Parabolic

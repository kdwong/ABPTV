import LanglandsLean.RepresentationTheory.HarishChandra.Duality.NonzeroContragredient
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.ProperMaps
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ComparisonInduction
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualAdmissible

/-! # The long image by vanishing on proper submodules -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K p q l g E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  (A : Splitting e q) (B : Splitting e p)
  (ν : LieCharacter ℂ l) {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  (hτ : IsGKModule Q τ d)

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "O" => (induction B.r ν τ d P e.i B.j)
local notation "D₊" => (induction A.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i A.j)
local notation "X₊" => (joint (I).compact (I).differential)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "D₋" => (induction B.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i B.j)

set_option maxHeartbeats 3200000 in
/-- The two vanishing statements imply the greatest kernel, least
image and uniqueness up to scalar for every nonzero long map.

Blueprint: harish_chandra.vanishing_comparison
-/
theorem vanishing_comparison
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ)
    (hpos : ∀ C : Subrepresentation X₊, C ≠ ⊤ →
      ∀ U : IntertwiningMap C.toRepresentation (O).obj.ρ, U = 0)
    (hneg : ∀ C : Subrepresentation (joint (D₋).compact (D₋).differential), C ≠ ⊤ →
      ∀ U : IntertwiningMap C.toRepresentation (D₊).obj.ρ, U = 0)
    (T : IntertwiningMap X₊ (O).obj.ρ) (hn : T ≠ 0) :
    IsGreatest {C : Subrepresentation X₊ | C ≠ ⊤} (T.ker _ _) ∧
    IsLeast {C : Subrepresentation (O).obj.ρ | C ≠ ⊥} (T.range _ _) ∧
    ∀ U : IntertwiningMap X₊ (O).obj.ρ, ∃! c : ℂ, U = c • T := by
  obtain ⟨hk,_,hm⟩ := kernel_of_proper_vanishing hpos T hn
  have hn' : ∃ T' : IntertwiningMap (joint (D₋).compact (D₋).differential) (D₊).obj.ρ,
      T' ≠ 0 := by
    obtain ⟨α⟩ := A.dual_equiv ν hτ hν hν₀ had
    obtain ⟨β⟩ := B.dual_equiv ν hτ hν hν₀ had
    rw [GK.joint_eq]
    have hf : ∃ U : Hom (I).compact (I).differential (O).compact (O).differential, U ≠ 0 := by
      unfold Hom
      rw [GK.joint_eq O]
      exact ⟨T,hn⟩
    obtain ⟨U,hu⟩ := hf
    exact ⟨_,transport_nonzero β.symm α.symm one_ne_zero
      (Hom.contragredient_ne_zero (I).compatible (O).compatible U hu)⟩
  obtain ⟨T',ht'⟩ := hn'
  have hk' := (kernel_of_proper_vanishing hneg T' ht').1
  exact ⟨hk,compare_induction A B ν hτ hν hν₀ had T hk hm T' hk'⟩

end Langlands.HarishChandra.Parabolic

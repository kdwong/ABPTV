import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.OppositeInduction
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.LongComparison
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.MonoformSocle
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.ProperMaps

/-! # The long operator from vanishing on one side -/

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
  (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]
  {a : l}

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "O" => (induction B.r ν τ d P e.i B.j)
local notation "X₊" => (joint (I).compact (I).differential)

include hτ
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2600000 in
/-- A single vanishing statement suffices when the target is monoform.

Blueprint: harish_chandra.monoform_long
-/
theorem monoform_long (ho : Opposite A B a) {ψ : ℂ → LieCharacter ℂ l} (L : IsGradingLine e a ψ)
    (hν : ∀ k Z, ν (Q.adjoint k Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ)
    (hV : IsHarishChandraModule P (I).compact (I).differential)
    (hv : ∀ C : Subrepresentation X₊, C ≠ ⊤ →
      ∀ U : IntertwiningMap C.toRepresentation (O).obj.ρ, U = 0)
    (hm : IsMonoform (O).obj.ρ) :
    ∃ T : IntertwiningMap X₊ (O).obj.ρ, T ≠ 0 ∧
      IsGreatest {C : Subrepresentation X₊ | C ≠ ⊤} (T.ker _ _) ∧
      IsLeast {C : Subrepresentation (O).obj.ρ | C ≠ ⊥} (T.range _ _) ∧
      ∀ U : IntertwiningMap X₊ (O).obj.ρ, ∃! c : ℂ, U = c • T := by
  obtain ⟨T,hn⟩ := opposite_induction A B ν hτ ho hν hν₀ had
    L.compact L.stabilizer L.symmetric hV.2.2
  obtain ⟨hk,hir,hzero⟩ := kernel_of_proper_vanishing hv T hn
  have hs := hm.least (T.range _ _)
  have hi := harish_chandra_range (I).compatible hV.2.1 O T hk
  exact ⟨T,hn,hk,hs,scalar_of_head_multiplicity T hs hzero hk
    (scalar_automorphism (P := P) (T.range _ _).toRepresentation hi)⟩

end Langlands.HarishChandra.Parabolic

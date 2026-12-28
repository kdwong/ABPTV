import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.RayHead
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.EvaluationRay
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ParabolicPairing
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.OrdinaryVanishing

/-! # Generation of the standard source from ordinary coinvariants -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

open Jacquet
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
  {a : l} {ω : ℂ}

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "O" => (induction B.r ν τ d P e.i B.j)
local notation "D₊" => (induction A.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i A.j)
local notation "X₊" => (joint (I).compact (I).differential)
local notation "ε" => (compact_evaluation P e.i A.j A.r (dualCharacter ν) (dual τ) (dualLie hτ))
local notation "χ" => (halfTrace A.r (A.t a) - ν a - ω)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable [Module.Finite ℂ g]
local notation "R₋" => (B.coinvariants (I).compatible)

set_option maxHeartbeats 3500000 in
/-- The greatest proper submodule, hence finite generation of the standard
module, follows from the two comparison directions at ordinary exponents.
No nonzero operator or finite generation of the induction is assumed.

Blueprint: harish_chandra.ordinary_generation
-/
theorem ordinary_generation (ho : Opposite A B a)
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (hb : ExcludesRay ((D₊).differential (e.b a)) ((D₊).differential '' A.positiveDirections a)
      χ (LinearMap.ker (ε).toLinearMap))
    (hc : ∀ z, OppositeExponents (I).compatible (B.positiveDirections (-a))
      (A.positiveDirections a) (e.b a) z)
    (hr : IsHarishChandraModule Q (R₋).compact (R₋).differential)
    (hl : GradedPairing
      (positive_stable (dualLie (I).compatible) (A.positive_eigen a))
      (positive_stable (I).differential (B.positive_eigen (-a)))) :
    (∃ U : Subrepresentation X₊, IsGreatest {C | C ≠ ⊤} U) ∧
    IsFinitelyGeneratedLieAction (I).differential := by
  obtain ⟨δ,hs,hsep,hb'⟩ := A.dual_quotient ν hτ hν hν₀ had hb
  have := dual_irreducible hτ had
  have := irreducible A.r (dualCharacter ν) (dual τ) (dualLie hτ) (fun x ↦ ⟨_,A.rt x⟩)
  apply head_of_ordinary (I).compatible δ hsep hb' hc
  let z := dualEvaluation (I).compatible e.i A.j A.r ν hτ δ
  have hz : ∃ f, z f ≠ 0 := by
    have := dual_nontrivial hτ
    obtain ⟨x,hx⟩ := exists_ne (0 : (finitePart τ.dual).toSubmodule)
    obtain ⟨f,hf⟩ := hs x
    exact ⟨f, fun h ↦ hx (hf.symm.trans (Subtype.ext h))⟩
  have hw := dualEvaluation_weight (I).compatible A ν hτ δ hω
  have hn := dualEvaluation_radical (I).compatible A ν hτ δ a
  have hq : ExcludesRay (dualLie (I).compatible (e.b a))
      (dualLie (I).compatible '' A.positiveDirections a) χ (LinearMap.ker z) := by
    obtain ⟨b,hb₀,hb₁⟩ := hb'
    exact ⟨b,hb₀,fun v hv ↦ hb₁ v (Subtype.ext hv)⟩
  have hp := B.coinvariants_polynomial (I).compatible hr ho.symm.fixed ho.symm.central
  rw [← ho.symm.filtration_eq (I).differential] at hp
  obtain ⟨S,hS,hg⟩ := positive_grading (dualLie (I).compatible) (A.positive_eigen a)
  obtain ⟨T,hT,hg'⟩ := positive_grading (I).differential (B.positive_eigen (-a))
  have hh := hl.of_evaluation hg hS hg' hT hp z hz hw hn hq
  rwa [map_neg e.b] at hh

end Langlands.HarishChandra.Parabolic

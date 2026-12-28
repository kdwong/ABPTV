import LanglandsLean.RepresentationTheory.HarishChandra.Duality.BidualEvaluation
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetRoots
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducedCokernel
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.DualEvaluation
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.LeadingQuotient

/-! # Ordinary eigenforms on the induction of a bidual -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic.Splitting

open Jacquet
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K p l g E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  (A : Splitting e p) (ν : LieCharacter ℂ l)
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  (h : IsGKModule Q τ d) {a : l} {χ : ℂ}

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "ε" => (compact_evaluation P e.i A.j A.r ν τ d)
local notation "D₂" => (induction A.r (dualCharacter (dualCharacter ν)) (dual (dual τ))
  (dualLie (contragredient h)) P e.i A.j)
local notation "ε₂" => (compact_evaluation P e.i A.j A.r (dualCharacter (dualCharacter ν))
  (dual (dual τ)) (dualLie (contragredient h)))

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2100000 in
/-- The same ordinary eigenforms factor through evaluation
when the inducing module is replaced by its bidual.

Blueprint: harish_chandra.bidual_leading
-/
theorem bidual_leading {N : Set g} (ha : Q.group.FiniteMultiplicities τ)
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (hb : IsLeadingQuotient ((I).differential (e.b a)) ((I).differential '' N)
      χ (LinearMap.ker (ε).toLinearMap)) :
    IsLeadingQuotient ((D₂).differential (e.b a)) ((D₂).differential '' N)
      χ (LinearMap.ker (ε₂).toLinearMap) := by
  have hν' : dualCharacter (dualCharacter ν) = ν := LieHom.ext fun Y ↦ neg_neg (ν Y)
  rw [hν']
  obtain ⟨j,hj,_⟩ := bidual_evaluation h ha
  let T := inducedHom P e.i A.j A.r ν j
  refine hb.map (T := T.toLinearMap)
    (fun X v ↦ T.isIntertwining _ _ (FreeMonoid.of (.inr X)) v) ?_
  intro w hw
  obtain ⟨v,rfl⟩ := A.induced_surjective ν hν hν₀ h j hj.surjective w
  refine ⟨v,?_,rfl⟩
  apply hj.injective
  change j ((ε) v) = j 0
  rw [map_zero,← inducedHom_apply P e.i A.j A.r ν j v]
  exact hw

end Langlands.HarishChandra.Parabolic.Splitting

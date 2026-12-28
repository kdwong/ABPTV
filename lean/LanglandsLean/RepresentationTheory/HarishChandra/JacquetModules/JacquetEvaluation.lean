import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEstimate
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ComparisonInduction
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.EvaluationSurjective

/-! # Transporting evaluation and the first quotient through contragredience -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

open Jacquet PairInduction
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K q l g E : Type*} [Group H] [Group K]
  [LieRing q] [LieAlgebra ℂ q]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  (A : Splitting e q)
  (ν : LieCharacter ℂ l) {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  (hτ : IsGKModule Q τ d)

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "D₊" => (induction A.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i A.j)
local notation "U₀" => (joint (dual τ) (action A.r (dualCharacter ν) (dualLie hτ)))
local notation "Xdual" => (joint (dual (I).compact) (dualLie (I).compatible))
local notation "ε" => (compact_evaluation P e.i A.j A.r (dualCharacter ν) (dual τ) (dualLie hτ))

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000

include hτ in
/-- Surjectivity of normalized evaluation for a split parabolic.

Blueprint: harish_chandra.jacquet_evaluation
-/
theorem Splitting.evaluation_onto
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0) :
    Function.Surjective (compact_evaluation P e.i A.j A.r ν τ d) := by
  apply evaluation_surjective P e.i A.j A.r ν τ d hτ e.pull e.point A.sum _ _ e.closed
  · intro Y Z h
    obtain ⟨U,rfl,rfl⟩ := A.intersection Y Z h
    exact ⟨U, A.rt _, by rw [A.rt, hν₀, A.halfTrace_compact, add_zero], e.tangent U⟩
  · intro k Y
    obtain ⟨W,hw,hr⟩ := A.stable k Y
    exact ⟨W, hw, hr, by rw [hr, hν, A.halfTrace_invariant k Y W hw]⟩

/-- State the ordinary exponent condition directly on induction from
the dual inducing representation. The choice of contragredient
isomorphism does not enter this condition.

Blueprint: harish_chandra.jacquet_evaluation
-/
theorem Splitting.dual_quotient
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ)
    {a : g} {R : Set g} {χ : ℂ}
    (hb : ExcludesRay ((D₊).differential a) ((D₊).differential '' R) χ
      (LinearMap.ker (ε).toLinearMap)) :
    ∃ δ : IntertwiningMap ((Xdual).comp (inclusion e.i A.j)) U₀,
      Function.Surjective δ ∧ (∀ f, (∀ w, δ (Xdual w f) = 0) → f = 0) ∧
      ExcludesRay (dualLie (I).compatible a) (dualLie (I).compatible '' R) χ
        (LinearMap.ker δ.toLinearMap) := by
  obtain ⟨c⟩ := A.dual_equiv ν hτ hν hν₀ had
  obtain ⟨δ,he,hs⟩ := dual_morphism P (inclusion e.i A.j) U₀ c
  have hδ (f) : δ f = ε (c.symm f) := he f
  refine ⟨δ, ?_, hs, ?_⟩
  · have ho := A.evaluation_onto (dualCharacter ν) (contragredient hτ)
      (fun k Z ↦ congrArg Neg.neg (hν k Z))
      (fun Y ↦ (congrArg Neg.neg (hν₀ Y)).trans neg_zero)
    intro x
    obtain ⟨v,hv⟩ := ho x
    exact ⟨c v, (hδ _).trans (by rw [c.symm_apply_apply]; exact hv)⟩
  · have ht (X : g) (v : (D₊).obj) :
        c.toLinearMap ((D₊).differential X v) = dualLie (I).compatible X (c.toLinearMap v) :=
      c.isIntertwining _ _ (FreeMonoid.of (.inr X)) v
    refine ExcludesRay.map (T := c.toLinearMap) hb ht ?_
    intro f hf
    exact ⟨c.symm f, (hδ f).symm.trans hf, c.apply_symm_apply f⟩

end Langlands.HarishChandra.Parabolic

import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.LeadingHead
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.ReversePairing
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.LeadingVanishing
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEvaluation

/-! # Finite generation by minimal ordinary comparison -/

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
  (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]
  {a : l} {ω : ℂ}

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "D₊" => (induction A.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i A.j)
local notation "X₊" => (joint (I).compact (I).differential)
local notation "ε" => (compact_evaluation P e.i A.j A.r (dualCharacter ν) (dual τ) (dualLie hτ))
local notation "χ" => (halfTrace A.r (A.t a) - ν a - ω)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


local notation "U₀" => (joint (dual τ) (action A.r (dualCharacter ν) (dualLie hτ)))
local notation "Xdual" => (joint (dual (I).compact) (dualLie (I).compatible))

set_option maxHeartbeats 3900000 in
/-- The simple quotient and finite generation follow from the two directions
of minimal Jacquet comparison and the leading ordinary eigenform estimate.

Blueprint: harish_chandra.minimal_generation
-/
theorem minimal_generation [Module.Finite ℂ g]
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (M : Set g) (R : Set l) (hR : ∀ Y ∈ R, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
    (hz : power (dualLie hτ '' R) 1 ≠ ⊤)
    (hb : IsLeadingQuotient ((D₊).differential (e.b a))
      ((D₊).differential '' (A.positiveDirections a ∪ e.b '' R))
      χ (LinearMap.ker (ε).toLinearMap))
    (hp : HasMinimalPairings (I).compatible M (A.positiveDirections a ∪ e.b '' R) (e.b a))
    (hr : HasReversePairing (I).compatible M (A.positiveDirections a ∪ e.b '' R) (e.b a)) :
    (∃ U : Subrepresentation X₊, IsGreatest {C | C ≠ ⊤} U) ∧
    IsFinitelyGeneratedLieAction (I).differential := by
  let N := A.positiveDirections a ∪ e.b '' R
  obtain ⟨c⟩ := A.dual_equiv ν hτ hν hν₀ had
  obtain ⟨δ,heq,hs⟩ := dual_morphism P (inclusion e.i A.j) U₀ c
  have hδ (f) : δ f = ε (c.symm f) := heq f
  have ht (X : g) (v : (D₊).obj) :
      c.toLinearMap ((D₊).differential X v) = dualLie (I).compatible X (c.toLinearMap v) :=
    c.isIntertwining _ _ (FreeMonoid.of (.inr X)) v
  have hb' : IsLeadingQuotient (dualLie (I).compatible (e.b a))
      (dualLie (I).compatible '' N) χ (LinearMap.ker δ.toLinearMap) :=
    hb.map ht (fun f hf ↦ ⟨c.symm f,(hδ f).symm.trans hf,c.apply_symm_apply f⟩)
  have := dual_irreducible hτ had
  have := irreducible A.r (dualCharacter ν) (dual τ) (dualLie hτ) (fun x ↦ ⟨_,A.rt x⟩)
  apply head_of_leading (I).compatible δ hs hb' (fun _ _ ↦ hp.compare _)
  apply hr.ordinary
  have hn : c.symm.toIntertwiningMap ≠ 0 := by
    have := dual_nontrivial hτ
    obtain ⟨x,hx⟩ := exists_ne (0 : (finitePart τ.dual).toSubmodule)
    obtain ⟨v,hv⟩ := A.evaluation_onto (dualCharacter ν) (contragredient hτ)
      (fun k Z ↦ congrArg Neg.neg (hν k Z))
      (fun Y ↦ (congrArg Neg.neg (hν₀ Y)).trans neg_zero) x
    intro he
    have hv' : c.symm (c v) = 0 := DFunLike.congr_fun he (c v)
    rw [c.symm_apply_apply] at hv'
    exact hx (hv.symm.trans (by rw [hv',map_zero]))
  have hw (f : (finitePart τ.dual).toSubmodule) : dualLie hτ a f = (-ω) • f := by
    refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
    change -f.val (d a x) = -ω * f.val x
    rw [hω,map_smul,smul_eq_mul,neg_mul]
  have he := A.minimal_eigenform (dualCharacter ν) hw R hR hz c.symm.toIntertwiningMap hn
  have hχ : dualCharacter ν a + halfTrace A.r (A.t a) + -ω = χ := by
    change -(ν a) + _ + _ = _
    abel
  rwa [hχ] at he

end Langlands.HarishChandra.Parabolic

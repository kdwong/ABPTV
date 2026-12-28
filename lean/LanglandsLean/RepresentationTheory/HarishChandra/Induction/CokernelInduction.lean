import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.WeightFiltration
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.EvaluationSubmodule
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEvaluation

/-! # Weights on a quotient of normalized induction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic.Splitting

open Jacquet PairInduction
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K p l g E V Z : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  (A : Splitting e p) (ν : LieCharacter ℂ l)
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E} [(joint τ d).IsIrreducible]
  {σ : Representation ℂ K V} {ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {π : Representation ℂ K Z} {δ : g →ₗ⁅ℂ⁆ Module.End ℂ Z}

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "ε" => (compact_evaluation P e.i A.j A.r ν τ d)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

/-- Evaluation of the range of a nonzero morphism onto the inducing module.

Blueprint: harish_chandra.cokernel_induction
-/
theorem evaluate_range (f : Hom σ ρ (I).compact (I).differential) (hf : f ≠ 0) :
    Function.Surjective ((ε).toLinearMap.comp f.toLinearMap) := by
  have := irreducible A.r ν τ d (fun x ↦ ⟨_,A.rt x⟩)
  let u : IntertwiningMap (joint σ ρ) (I).obj.ρ :=
    ⟨f.toLinearMap,fun w ↦ by rw [← GK.joint_eq (I)]; exact f.isIntertwining' w⟩
  have hu : u.range _ _ ≠ ⊥ := by
    intro he
    apply hf
    refine DFunLike.ext _ _ fun x ↦ ?_
    have hx : u x ∈ u.range _ _ := ⟨x,rfl⟩
    rw [he] at hx
    exact hx
  intro x
  obtain ⟨y,⟨v,rfl⟩,hy⟩ :=
    evaluate_submodule P (inclusion e.i A.j) (joint τ (action A.r ν d)) (u.range _ _) hu x
  exact ⟨v,hy⟩

/-- Each quotient annihilating this image loses the initial evaluation term.

Blueprint: harish_chandra.cokernel_induction
-/
theorem quotient_exponent (f : Hom σ ρ (I).compact (I).differential) (hf : f ≠ 0)
    (q : Hom (I).compact (I).differential π δ) (hq : Function.Surjective q)
    (he : ∀ v, q (f v) = 0) {a : p} {N : Set g} {S : Set ℝ} {b : ℝ}
    (h : HasWeightFiltration ((I).differential (A.j a)) ((I).differential '' N)
      (LinearMap.ker (ε).toLinearMap) S)
    (hb : ∀ r ∈ S, r < b) {η : ℂ} (hη : η ∈ exponents (δ (A.j a)) (δ '' N)) :
    η.re < b := by
  refine h.quotient hb f.toLinearMap q.toLinearMap hq he (A.evaluate_range ν f hf)
    ?_ (Hom.lie q) hη
  intro v hv
  change ε v = 0 at hv
  change ε ((I).differential (A.j a) v) = 0
  rw [compact_evaluation_lie, hv, map_zero]

end Langlands.HarishChandra.Parabolic.Splitting

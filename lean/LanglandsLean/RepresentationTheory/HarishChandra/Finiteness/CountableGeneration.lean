import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.CountableCells
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ComparisonInduction
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.GenerationFromTruncation
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualAdmissible
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.MinimalMonoform

/-! # Generation of a contragredient pair of inductions -/

noncomputable section

open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι ℝ X Y}
  {b : P₀.Base} {J : Set ι} {ξ ρM : X} {x : Dual ℝ X} {m : ι → ℝ}

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p : Type*} [LieRing p] [LieAlgebra ℂ p]
  {A : Splitting e p} {a : l}

variable {u : Type*} [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  {E : Type*} [AddCommGroup E] [Module ℂ E]
  (ν : LieCharacter ℂ l) {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  (hτ : IsGKModule Q τ d)
  (M : Set l) (Z : Dual ℝ X → l)

set_option quotPrecheck false
local notation "I" => (Parabolic.induction A.r ν τ d P e.i A.j)
local notation "D₊" => (Parabolic.induction A.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i A.j)
local notation "N₊" => ((D₊).differential '' A.positiveDirections a)
local notation "N₀" => ((D₊).differential '' (e.b '' M))
local notation "ε" => (compact_evaluation P e.i A.j A.r (dualCharacter ν) (dual τ) (dualLie hτ))

universe u₀

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000 in
/-- The family of localized terms and bounds for the submodule exponents
of one induction suffice for both generation statements.

Blueprint: unitary_shimura.countable_generation
-/
theorem generated_pair
    (hν : ∀ h Y, ν (Q.adjoint h Y) = ν Y) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ)
    (hf : Module.Finite ℂ ((finitePart τ.dual).toSubmodule ⧸ power (dualLie hτ '' M) 1))
    (he₁ : Bruhat.HasCountableCellFiltration.{u₀} P₀ b J m ξ ρM x
      (fun y ↦ dualLie hτ (Z y)) (dualLie hτ '' M)
      ((D₊).differential (e.b a)) (N₊ ∪ N₀) (LinearMap.ker (ε).toLinearMap))
    (i : u →ₗ⁅ℂ⁆ g)
    (hi : Submodule.span ℂ (Set.range i) =
      Submodule.span ℂ (A.positiveDirections a ∪ e.b '' M))
    {H₀ : g} {S₀ : Finset g} {S : Submodule ℂ g} (hI : Osborne.IsIwasawa P i S H₀ S₀)
    {b₁ b₂ : ℝ} (hb : HasBoundedExponents (D₊).compact (D₊).differential i H₀ b₁ b₂) :
    IsFinitelyGeneratedLieAction (D₊).differential ∧ IsFinitelyGeneratedLieAction (I).differential := by
  have := Q.finite
  have hspan : Module.Finite ℂ (Submodule.span ℂ (dualLie hτ '' M)) :=
    by
      change Module.Finite ℂ (Submodule.span ℂ ((dualLie hτ).toLinearMap '' M))
      rw [← Submodule.map_span]
      infer_instance
  have hu := congrArg (Submodule.map (D₊).differential.toLinearMap) hi
  rw [Submodule.map_span,Submodule.map_span,← Set.range_comp,Set.image_union] at hu
  have he : power (Set.range ((D₊).differential.comp i)) = power (N₊ ∪ N₀) :=
    power_eq_of_span hu
  have hq : Module.Finite ℂ ((D₊).obj ⧸ power (Set.range ((D₊).differential.comp i)) 1) := by
    rw [he]
    exact he₁.finite
  have hj := regular_restriction (G := P.group) (D := Q.group) e.i e.pull e.point
  have ha := finite_multiplicities P e.i A.j A.r (dualCharacter ν) (dual τ) (dualLie hτ)
    A.sum hj Q.reductive (dual_admissible Q.reductive hτ.1 had)
  have ht := finite_multiplicities P e.i A.j A.r ν τ d A.sum hj Q.reductive had
  obtain ⟨r⟩ := A.dual_equiv ν hτ hν hν₀ had
  refine hb.finite_pair hI (D₊).compatible ha hq (I).compatible ht ?_
  rw [GK.joint_eq]
  exact r

end Langlands.RealCoveringGroups

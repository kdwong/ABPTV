import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.LeadingQuotient
import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedTests
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetInduction

/-! # The minimal ordinary eigenforms of a tempered induction -/

noncomputable section

open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι ℝ X Y} [P₀.IsCrystallographic] [P₀.IsReduced] [P₀.flip.IsReduced]
  {b : P₀.Base} {J : Set ι} [Fintype J] {ξ ρM : X} {x : Dual ℝ X} {m : ι → ℝ}
  (hξ : IsParabolicallyPositive P₀ b J (P₀.toLinearMap ξ))
  (hx : IsParabolicallyPositive P₀.flip b.flip J x)
  (hm : ∀ (v : P₀.weylGroup) i, m (P₀.weylGroupToPerm v i) = m i)

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p : Type*} [LieRing p] [LieAlgebra ℂ p]
  {A : Splitting e p} {a : l}


variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  (η : LieCharacter ℂ l) (τ : Representation ℂ H E) (d : l →ₗ⁅ℂ⁆ End ℂ E)
  (M : Set l) (Z : Dual ℝ X → l) {χ : ℂ}

set_option quotPrecheck false
local notation "I" => (Parabolic.induction A.r η τ d P e.i A.j)
local notation "N₊" => ((I).differential '' A.positiveDirections a)
local notation "N₀" => ((I).differential '' (e.b '' M))
local notation "ε" => (compact_evaluation P e.i A.j A.r η τ d)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include hξ hx hm


set_option maxHeartbeats 2450000 in
/-- The minimal eigenform estimate follows before any passage
to ordinary coinvariants for a larger parabolic.

Blueprint: unitary_shimura.tempered_leading
-/
theorem tempered_leading
    (hf : Module.Finite ℂ (E ⧸ power (d '' M) 1))
    (hc : ∀ i j, ⁅Z i,Z j⁆ = 0)
    (hM : ∀ Y ∈ M, ∃ (i : ι) (c : ℝ), 0 < c ∧ b.IsPos i ∧
      P₀.coroot i ∈ Submodule.span ℝ (P₀.coroot '' J) ∧
      ∀ y : Dual ℝ X, ⁅Z y,Y⁆ = ((c * y (P₀.root i) : ℝ) : ℂ) • Y)
    (ht : HasTemperedExponents P₀ J ρM (fun y ↦ d (Z y)) (d '' M))
    (he : HasBruhatExpansion P₀ b J m ξ ρM x (fun y ↦ d (Z y)) (d '' M)
      ((I).differential (e.b a)) (N₊ ∪ N₀) (LinearMap.ker (ε).toLinearMap))
    (hχ : χ.re = x (restrictedHalfSum P₀ b m) - x ξ) :
    IsLeadingQuotient ((I).differential (e.b a))
      ((I).differential '' (A.positiveDirections a ∪ e.b '' M))
      χ (LinearMap.ker (ε).toLinearMap) := by
  have hU : ∀ v ∈ LinearMap.ker (ε).toLinearMap,
      (I).differential (e.b a) v ∈ LinearMap.ker (ε).toLinearMap := by
    intro v hv
    change ε v = 0 at hv
    change ε ((I).differential (e.b a) v) = 0
    rw [← A.jt a, compact_evaluation_lie, hv, map_zero]
  apply leading_of_tests (N := (I).differential '' (A.positiveDirections a ∪ e.b '' M)) hU
  intro f hf'
  exact tempered_tests (A := A) (a := a) hξ hx hm η τ d M Z hf hc hM ht he hχ f hf'

end Langlands.RealCoveringGroups

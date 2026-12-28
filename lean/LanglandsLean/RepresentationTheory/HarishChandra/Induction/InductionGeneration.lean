import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.GenerationEvaluation
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CoinvariantSeparation
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ComparisonInduction
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSimplicity

/-! # Finite generation of normalized induction from bounded compact subspaces -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

open Jacquet
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

universe κ γ v

variable {K : Type κ} {g : Type γ} {E : Type v} {H l u p : Type*}
  [Group H] [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l] [LieRing p] [LieAlgebra ℂ p]
  [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l]
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  [(joint τ d).IsIrreducible]
  (A : Splitting e p) (ν : LieCharacter ℂ l) (hτ : IsGKModule Q τ d)
  {i : u →ₗ⁅ℂ⁆ l} {a : Submodule ℂ l} {H₀ : l} {B : Finset l}

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "ε" => (compact_evaluation P e.i A.j A.r ν τ d)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable [HasCentralRadical ℂ g] [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  {ι : Type*} [Fintype ι] {X : ι → g} {z : ι → P.group.Lie}
  {d₀ a₀ : ι → ι → ι → ℝ} {k₀ : ι}

local notation "D₊" => (induction A.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i A.j)

set_option maxHeartbeats 1800000 in
/-- Finite generation from bounded compact subspaces of the induced contragredient.

Blueprint: harish_chandra.induction_generation
-/
theorem Splitting.generated_induction
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ)
    (hI : Osborne.IsIwasawa Q i a H₀ B) (hn : ∀ X ∈ a, X ∈ i.range.normalizer)
    (hz : Casimir.IsCompactForm.{max κ γ v,_,_,_} P z)
    (ha : Casimir.IsAdapted P z X d₀ a₀ k₀)
    (hX : ∀ k, ∃ Y, A.j Y = X k - P.embedding (z k) ∧ A.r Y ∈ i.range.normalizer)
    (hfin : ∀ b, Module.Finite ℂ (Casimir.sublevel
      (fun k ↦ (D₊).differential (P.embedding (z k))) b)) :
    IsFinitelyGeneratedLieAction (I).differential := by
  have := dual_irreducible hτ had
  obtain ⟨hf,hsep,he⟩ := A.coinvariant_separation (dualCharacter ν) (contragredient hτ)
    (dual_admissible Q.reductive hτ.1 had) hI hn
  obtain ⟨e'⟩ := A.dual_equiv ν hτ hν hν₀ had
  refine hz.generated_evaluation (D₊).compatible ha hfin _ hsep ?_ (I).compatible ?_
  · intro k
    obtain ⟨Y,hY,hR⟩ := hX k
    rw [← hY]
    exact he Y hR
  · rw [GK.joint_eq]
    exact e'

end Langlands.HarishChandra.Parabolic

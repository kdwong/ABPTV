import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InductionGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactCompatibility
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteSublevel

/-! # Algebraic finite generation of normalized induction -/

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

set_option maxHeartbeats 2200000

include hτ in
/-- Arbitrary twists of irreducible admissible Levi data give Harish-Chandra modules.

Blueprint: harish_chandra.algebraic_generation
-/
theorem Splitting.harish_chandra_induction
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ)
    (hI : Osborne.IsIwasawa Q i a H₀ B) (hn : ∀ X ∈ a, X ∈ i.range.normalizer)
    (hz : Casimir.IsCompactForm.{max κ γ v,_,_,_} P z)
    (ha : Casimir.IsAdapted P z X d₀ a₀ k₀)
    (hX : ∀ k, ∃ Y, A.j Y = X k - P.embedding (z k) ∧ A.r Y ∈ i.range.normalizer)
    (hspan : Casimir.HasIntegralSpan P z) :
    IsHarishChandraModule P (I).compact (I).differential := by
  have hj := regular_restriction (G := P.group) (D := Q.group) e.i e.pull e.point
  have hm := finite_multiplicities P e.i A.j A.r ν τ d A.sum hj Q.reductive had
  refine ⟨(I).compatible,hm,A.generated_induction ν hτ hν hν₀ had hI hn hz ha hX ?_⟩
  have := dual_irreducible hτ had
  obtain ⟨hf,hsep,_⟩ := A.coinvariant_separation (dualCharacter ν) (contragredient hτ)
    (dual_admissible Q.reductive hτ.1 had) hI hn
  exact hz.finite_sublevel (D₊).compatible hspan _ hsep

/-- The two inductions used in the compact pairing.

Blueprint: harish_chandra.algebraic_generation
-/
theorem Splitting.algebraic_generation
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ)
    (hI : Osborne.IsIwasawa Q i a H₀ B) (hn : ∀ X ∈ a, X ∈ i.range.normalizer)
    (hz : Casimir.IsCompactForm.{max κ γ v,_,_,_} P z)
    (ha : Casimir.IsAdapted P z X d₀ a₀ k₀)
    (hX : ∀ k, ∃ Y, A.j Y = X k - P.embedding (z k) ∧ A.r Y ∈ i.range.normalizer)
    (hspan : Casimir.HasIntegralSpan P z) :
    IsHarishChandraModule P (D₊).compact (D₊).differential ∧
    IsHarishChandraModule P (I).compact (I).differential := by
  have := dual_irreducible hτ had
  exact ⟨A.harish_chandra_induction (dualCharacter ν) (contragredient hτ)
    (fun k Y ↦ congrArg Neg.neg (hν k Y)) (fun Y ↦ (congrArg Neg.neg (hν₀ Y)).trans neg_zero)
    (dual_admissible Q.reductive hτ.1 had) hI hn hz ha hX hspan,
    A.harish_chandra_induction ν hτ hν hν₀ had hI hn hz ha hX hspan⟩

end Langlands.HarishChandra.Parabolic

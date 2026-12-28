import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.MonoformInduction
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.MonoformHead
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSimplicity

/-! # The Langlands quotient from ordinary coinvariants -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

open Jacquet
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K q l g E u : Type*} [Group H] [Group K]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u] [LieRing q] [LieAlgebra ℂ q]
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
local notation "V₊" => (joint (I).compact (I).differential)
local notation "ε" => (compact_evaluation P e.i A.j A.r (dualCharacter ν) (dual τ) (dualLie hτ))
local notation "χ" => (halfTrace A.r (A.t a) - ν a - ω)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1800000

/-- The finite contragredient of the standard induction is monoform
under the ordinary exponent and minimal nilradical hypotheses.

Blueprint: harish_chandra.ordinary_head
-/
theorem monoform_dual (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (i : u →ₗ⁅ℂ⁆ q) (hi : A.positiveDirections a ⊆ Set.range (A.j.comp i))
    (hg : IsFinitelyGeneratedLieAction ((D₊).differential.comp (A.j.comp i)))
    (hz : power (Set.range ((action A.r (dualCharacter ν) (dualLie hτ)).comp i)) 1 ≠ ⊤)
    (hb : ExcludesRay ((D₊).differential (e.b a)) ((D₊).differential '' A.positiveDirections a)
      χ (LinearMap.ker (ε).toLinearMap)) :
    IsMonoform (joint (dual (I).compact) (dualLie (I).compatible)) := by
  have := dual_irreducible hτ had
  have hω' (f : (finitePart τ.dual).toSubmodule) : dualLie hτ a f = -ω • f := by
    refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
    change -f.val (d a x) = -ω * f.val x
    rw [hω, map_smul, smul_eq_mul, neg_mul]
  obtain ⟨b⟩ := A.dual_equiv ν hτ hν hν₀ had
  apply IsMonoform.of_equiv _ b.symm
  refine monoform_induction A (dualCharacter ν) (contragredient hτ)
    (fun k Z ↦ congrArg Neg.neg (hν k Z))
    (fun Y ↦ (congrArg Neg.neg (hν₀ Y)).trans neg_zero) hω' i hi hg hz ?_
  rw [show dualCharacter ν a + halfTrace A.r (A.t a) + -ω = χ from by
    change -ν a + halfTrace A.r (A.t a) + -ω = χ
    abel]
  exact hb

/-- The greatest proper submodule, simple quotient and multiplicity
one. This argument does not use the opposite parabolic or a pairing
between Jacquet modules.

Blueprint: harish_chandra.ordinary_head
-/
theorem ordinary_head (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (i : u →ₗ⁅ℂ⁆ q) (hi : A.positiveDirections a ⊆ Set.range (A.j.comp i))
    (hg : IsFinitelyGeneratedLieAction ((D₊).differential.comp (A.j.comp i)))
    (hz : power (Set.range ((action A.r (dualCharacter ν) (dualLie hτ)).comp i)) 1 ≠ ⊤)
    (hb : ExcludesRay ((D₊).differential (e.b a)) ((D₊).differential '' A.positiveDirections a)
      χ (LinearMap.ker (ε).toLinearMap))
    (hf : IsFinitelyGeneratedLieAction (I).differential) :
    ∃ C : Subrepresentation V₊, IsGreatest {B | B ≠ ⊤} C ∧
      (GK.quotient (X := ofActions (I).compatible) C).obj.ρ.IsIrreducible ∧
      ∀ B : Subrepresentation V₊, B ≠ ⊤ → ∀ b :
        B.toRepresentation.IntertwiningMap
          (GK.quotient (X := ofActions (I).compatible) C).obj.ρ, b = 0 :=
  head_of_dual_monoform (I).compatible hf
    (monoform_dual A ν hτ hν hν₀ had hω i hi hg hz hb)

end Langlands.HarishChandra.Parabolic

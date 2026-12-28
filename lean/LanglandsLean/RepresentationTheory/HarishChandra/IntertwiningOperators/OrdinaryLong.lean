import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.OppositeInduction
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.OrdinaryGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.OrdinaryComparison

/-! # The long intertwining line of the normalized right adjoints -/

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

local notation "D₋" => (induction B.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i B.j)
local notation "D₂" =>
  (induction B.r (dualCharacter (dualCharacter ν)) (dual (dual τ))
    (dualLie (contragredient hτ)) P e.i B.j)
local notation "ε₂" =>
  (compact_evaluation P e.i B.j B.r (dualCharacter (dualCharacter ν))
    (dual (dual τ)) (dualLie (contragredient hτ)))
local notation "χ₂" => (halfTrace B.r (B.t (-a)) - dualCharacter ν (-a) - ω)

local notation "R₋" => (B.coinvariants (I).compatible)

set_option maxHeartbeats 5100000 in
/-- Ordinary exponent comparison gives the long intertwining line
and its image, directly for normalized induction. Neither finite
generation of the source nor a nonzero map is supplied.

Blueprint: harish_chandra.ordinary_long
-/
theorem ordinary_long [Module.Finite ℂ g] (ho : Opposite A B a)
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ)
    (hk : ∀ Z, killingForm ℂ g (e.b a) (P.embedding Z) = 0)
    (hs : ∀ k, (∀ X, killingForm ℂ g (e.b a) (P.adjoint k X) =
      killingForm ℂ g (e.b a) X) → ∃ h, k = e.i h)
    (hθ : ∃ s : Submodule ℂ g, (∀ X, ∃ Z Y, Y ∈ s ∧ X = P.embedding Z + Y) ∧
      ∀ Y ∈ s, ∀ X ∈ s, ∃ Z, ⁅Y,X⁆ = P.embedding Z)
    (hω : ∀ x, d a x = ω • x)
    (hb : ExcludesRay ((D₊).differential (e.b a)) ((D₊).differential '' A.positiveDirections a)
      χ (LinearMap.ker (ε).toLinearMap))
    (hc : ∀ z, OppositeExponents (I).compatible (B.positiveDirections (-a))
      (A.positiveDirections a) (e.b a) z)
    (hr : IsHarishChandraModule Q (R₋).compact (R₋).differential)
    (hl : GradedPairing
      (positive_stable (dualLie (I).compatible) (A.positive_eigen a))
      (positive_stable (I).differential (B.positive_eigen (-a))))
    (hb₂ : ExcludesRay ((D₂).differential (e.b (-a)))
      ((D₂).differential '' B.positiveDirections (-a)) χ₂ (LinearMap.ker (ε₂).toLinearMap))
    (he₂ : OppositeExponents (D₋).compatible (A.positiveDirections (- -a))
      (B.positiveDirections (-a)) (e.b (-a)) χ₂) :
    ∃ T : IntertwiningMap X₊ (O).obj.ρ, T ≠ 0 ∧
      IsGreatest {C : Subrepresentation X₊ | C ≠ ⊤} (T.ker _ _) ∧
      IsLeast {C : Subrepresentation (O).obj.ρ | C ≠ ⊥} (T.range _ _) ∧
      (T.range _ _).toRepresentation.IsIrreducible ∧
      (∀ U : IntertwiningMap X₊ (O).obj.ρ, ∃! c : ℂ, U = c • T) ∧
      harishChandra P (GK.submodule (X := O) (T.range _ _)) ∧
      ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
        (π : Representation ℂ (FreeMonoid (K ⊕ g)) Z), π.IsIrreducible →
        ∀ f : IntertwiningMap X₊ π, Function.Surjective f →
          ∃! α : Representation.Equiv π (T.range _ _).toRepresentation,
            ∀ v, (α (f v)).val = T v := by
  obtain ⟨_,hg⟩ := ordinary_generation A B ν hτ ho hν hν₀ had hω hb hc hr hl
  obtain ⟨T,hn⟩ := opposite_induction A B ν hτ ho hν hν₀ had hk hs hθ hg
  obtain ⟨hu,hv,hw⟩ := ordinary_comparison A B ν hτ ho hν hν₀ had hω hb (hc _) hb₂ he₂ T hn
  refine ⟨T,hn,hu,hv,irreducible_range T hu,hw,?_,?_⟩
  · have ha := finite_multiplicities P e.i A.j A.r ν τ d A.sum
      (regular_restriction e.i e.pull e.point) Q.reductive had
    exact harish_chandra_range (I).compatible ha O T hu
  · intro Z _ _ π hirr f hf
    exact equiv_range_of_simple_quotient T hu f hf

end Langlands.HarishChandra.Parabolic

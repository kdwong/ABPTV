import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.ProperExponents
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.SubmoduleEigenform
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSimplicity

/-! # Vanishing on proper submodules by ordinary exponents -/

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

set_option maxHeartbeats 2350000 in
/-- The ordinary exponent estimate, with comparison only for the indicated
weight, prevents every proper submodule from mapping to the opposite induction.

Blueprint: harish_chandra.ordinary_vanishing
-/
theorem ordinary_vanishing (ho : Opposite A B a)
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (hb : ExcludesRay ((D₊).differential (e.b a)) ((D₊).differential '' A.positiveDirections a)
      χ (LinearMap.ker (ε).toLinearMap))
    (he : OppositeExponents (I).compatible (B.positiveDirections (-a))
      (A.positiveDirections a) (e.b a) χ)
    (C : Subrepresentation X₊) (hc : C ≠ ⊤)
    (U : IntertwiningMap C.toRepresentation (O).obj.ρ) : U = 0 := by
  obtain ⟨δ,_,hsep,hb'⟩ := A.dual_quotient ν hτ hν hν₀ had hb
  have := dual_irreducible hτ had
  have := irreducible A.r (dualCharacter ν) (dual τ) (dualLie hτ) (fun x ↦ ⟨_,A.rt x⟩)
  have hv := OppositeExponents.vanish (I).compatible he δ hsep hb' C hc
  by_contra hu
  have hw (v : E) : d (-a) v = (-ω) • v := by rw [map_neg,LinearMap.neg_apply,hω,neg_smul]
  have hn := B.submodule_eigenform ν hw U hu
  have hχ : ν (-a) + halfTrace B.r (B.t (-a)) + -ω = χ := by
    rw [map_neg,map_neg,map_neg,ho.trace_eq]
    abel
  rw [hχ,map_neg] at hn
  exact hn hv

end Langlands.HarishChandra.Parabolic

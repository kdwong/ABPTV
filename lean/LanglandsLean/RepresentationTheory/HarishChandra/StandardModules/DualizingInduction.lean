import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.OrdinaryHead
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.DualizingTransport

/-! # The image theorem by a dualizing automorphism -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

open Jacquet
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

universe κ γ v

variable {K : Type κ} {g : Type γ} {E : Type v} {H p q l u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u] [LieRing q] [LieAlgebra ℂ q]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  (A : Splitting e q) (B : Splitting e p)
  (ν : LieCharacter ℂ l) {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]
  {a : l} {ω : ℂ}
  (c c' : PairEmbedding P P)

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "O" => (induction B.r ν τ d P e.i B.j)
local notation "D₊" => (induction A.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i A.j)
local notation "V₊" => (joint (I).compact (I).differential)
local notation "ε" => (compact_evaluation P e.i A.j A.r (dualCharacter ν) (dual τ) (dualLie hτ))
local notation "χ" => (halfTrace A.r (A.t a) - ν a - ω)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "θ" => (inclusion c.i c.b)
local notation "Dᵥ" => (joint (dual (I).compact) (dualLie (I).compatible))

set_option maxHeartbeats 2300000 in
/-- Take the ordinary exponent estimate on the dual standard module
and a dualizing automorphism taking B to A. The long operator and its
image are obtained without a pairing on completions.

Blueprint: harish_chandra.dualizing_induction
-/
theorem dualizing_induction (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (i : u →ₗ⁅ℂ⁆ q) (hi : A.positiveDirections a ⊆ Set.range (A.j.comp i))
    (hg : IsFinitelyGeneratedLieAction ((D₊).differential.comp (A.j.comp i)))
    (hz : power (Set.range ((action A.r (dualCharacter ν) (dualLie hτ)).comp i)) 1 ≠ ⊤)
    (hb : ExcludesRay ((D₊).differential (e.b a)) ((D₊).differential '' A.positiveDirections a)
      χ (LinearMap.ker (ε).toLinearMap))
    (hf : IsFinitelyGeneratedLieAction (I).differential)
    (hk : ∀ k, c.i (c'.i k) = k) (hc : ∀ X, c.b (c'.b X) = X)
    (b : H ≃* H) (t : p ≃ₗ⁅ℂ⁆ q) (f : l →ₗ⁅ℂ⁆ l) (hin : Function.Injective f)
    (hH : ∀ h, c.i (e.i h) = e.i (b h)) (ht : ∀ Y, c.b (B.j Y) = A.j (t Y))
    (hr : ∀ Y, A.r (t Y) = f (B.r Y)) (hn : ∀ X, ν (f X) = -ν X)
    (α : (finitePart τ.dual).toSubmodule ≃ₗ[ℂ] E)
    (hα : ∀ h x, α (dual τ (b h) x) = τ h (α x))
    (hα' : ∀ X x, α (dualLie hτ (f X) x) = d X (α x))
    (hd : ∀ J : GK.{max κ γ v} P, P.group.FiniteMultiplicities J.compact →
      J.obj.ρ.IsIrreducible → Nonempty (Representation.Equiv J.obj.ρ
        ((joint (dual J.compact) (dualLie J.compatible)).comp θ))) :
    ∃ T : IntertwiningMap V₊ (O).obj.ρ,
      IsGreatest {C : Subrepresentation V₊ | C ≠ ⊤} (T.ker _ _) ∧
      harishChandra P (GK.submodule (X := O) (T.range _ _)) ∧
      (T.range _ _).toRepresentation.IsIrreducible ∧
      IsLeast {C : Subrepresentation (O).obj.ρ | C ≠ ⊥} (T.range _ _) ∧
      ∀ U : IntertwiningMap V₊ (O).obj.ρ, ∃! z : ℂ, U = z • T := by
  have hm := monoform_dual A ν hτ hν hν₀ had hω i hi hg hz hb
  obtain ⟨a₀⟩ := A.dual_equiv ν hτ hν hν₀ had
  exact dualizing_of_monoform A B ν hτ c c' hν hν₀ had (hm.of_equiv a₀) hf
    hk hc b t f hin hH ht hr hn α hα hα' hd

end Langlands.HarishChandra.Parabolic

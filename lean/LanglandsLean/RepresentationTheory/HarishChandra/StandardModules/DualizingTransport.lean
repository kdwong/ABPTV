import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ComparisonInduction
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ParabolicTransport
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.DualizingImage

/-! # Parabolic transport of a monoform restricted dual -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

open Jacquet
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

universe κ γ v

variable {K : Type κ} {g : Type γ} {E : Type v} {H p q l : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  (A : Splitting e q) (B : Splitting e p)
  (ν : LieCharacter ℂ l) {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  (hτ : IsGKModule Q τ d)
  (c c' : PairEmbedding P P)

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "O" => (induction B.r ν τ d P e.i B.j)
local notation "D₊" => (induction A.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i A.j)
local notation "V₊" => (joint (I).compact (I).differential)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "θ" => (inclusion c.i c.b)
local notation "Dᵥ" => (joint (dual (I).compact) (dualLie (I).compatible))

set_option maxHeartbeats 2250000 in
/-- Given monoformness of induction from the contragredient data,
a dualizing automorphism identifies the simple quotient and the
simple submodule at the opposite end.

Blueprint: harish_chandra.dualizing_transport
-/
theorem dualizing_of_monoform (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hm : IsMonoform (D₊).obj.ρ)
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
  have hs : Function.Surjective θ := fun w ↦ ⟨_,c.inverse_words c' hk hc w⟩
  have hj := regular_restriction (G := P.group) (D := Q.group) e.i e.pull e.point
  have hx := finite_multiplicities P e.i A.j A.r ν τ d A.sum hj Q.reductive had
  obtain ⟨a₀⟩ := A.dual_equiv ν hτ hν hν₀ had
  have hm' := hm.of_equiv a₀.symm
  let a' : Representation.Equiv ((Dᵥ).comp θ) ((D₊).obj.ρ.comp θ) :=
    Representation.Equiv.mk a₀.symm.toLinearEquiv
      (fun w ↦ a₀.symm.toIntertwiningMap.isIntertwining' (θ w))
  obtain ⟨a₁,_⟩ := transport_induction (τ := dual τ) (d := dualLie hτ)
    (τ' := τ) (d' := d) A B (dualCharacter ν) ν c c' hk hc b t f hin hH ht hr
    (fun X ↦ (congrArg Neg.neg (hn X)).trans (neg_neg _)) α hα hα'
  exact dualizing_image (I).compatible O θ hx hf hm' hs hd (a'.trans a₁)

end Langlands.HarishChandra.Parabolic

import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.EigenformImage
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.EigenformTransport
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.EvaluationEigenform

/-! # Detection of the Langlands quotient on an ordered product -/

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

local notation "χ₀" => (ν (-a) + halfTrace B.r (B.t (-a)) + -ω)

set_option maxHeartbeats 2400000 in
/-- Arbitrary intermediate realizations are allowed. A composition
detected on the ordinary eigenforms has the irreducible image and
generates the full line of homomorphisms.

Blueprint: harish_chandra.algebraic_product
-/
theorem algebraic_product (ho : Opposite A B a)
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (hb : ExcludesRay ((D₊).differential (e.b a)) ((D₊).differential '' A.positiveDirections a)
      χ (LinearMap.ker (ε).toLinearMap))
    (hp : HasLeadingPairing (I).compatible e.i (A.positiveDirections a) (e.b a) χ)
    (hb₂ : ExcludesRay ((D₂).differential (e.b (-a)))
      ((D₂).differential '' B.positiveDirections (-a)) χ₂ (LinearMap.ker (ε₂).toLinearMap))
    (hp₂ : HasLeadingPairing (D₋).compatible e.i (B.positiveDirections (-a)) (e.b (-a)) χ₂)
    {u : Type*} [LieRing u] [LieAlgebra ℂ u] (i : u →ₗ⁅ℂ⁆ p)
    (hz : power (Set.range ((action B.r ν d).comp i)) 1 ≠ ⊤)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (FreeMonoid (K ⊕ g)) V}
    {σ : Representation ℂ (FreeMonoid (K ⊕ g)) W}
    (α : Representation.Equiv π X₊) (β : Representation.Equiv σ (O).obj.ρ)
    (U : IntertwiningMap π σ)
    (hu : Set.InjOn U.toLinearMap.dualMap (eigenforms σ
      (Set.range fun X ↦ FreeMonoid.of (.inr (B.j (i X))))
      (FreeMonoid.of (.inr (e.b (-a)))) χ₀ : Set _)) :
    let T := transport α β 1 U
    T ≠ 0 ∧ IsGreatest {C : Subrepresentation X₊ | C ≠ ⊤} (T.ker _ _) ∧
      (T.range _ _).toRepresentation.IsIrreducible ∧
      ∀ D : IntertwiningMap X₊ (O).obj.ρ, ∃! z : ℂ, D = z • T := by
  have hw (x : E) : d (-a) x = (-ω) • x := by
    rw [map_neg, LinearMap.neg_apply, hω, neg_smul]
  have he := B.evaluation_eigenform ν hτ hν hν₀ hw i hz
  obtain ⟨T,hk,_,hl⟩ := jacquet_comparison A B ν hτ ho hν hν₀ had hω hb hp hb₂ hp₂
  exact eigenform_image T hk (fun D ↦ (hl D).1) he _ (pullback_transport U α β one_ne_zero hu)

end Langlands.HarishChandra.Parabolic

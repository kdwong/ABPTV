import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.OrdinaryComparison
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.TransferLine
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IsCompactFamily
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardFiniteness
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactRestriction

/-! # Compact realizations and ordinary exponents -/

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
  {Ω : Type*} {x : Ω} {μ : Ω → LieCharacter ℂ l} {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]
  {a : l} {ω : ℂ}

set_option quotPrecheck false
local notation "I" => (induction A.r (μ x) τ d P e.i A.j)
local notation "O" => (induction B.r (μ x) τ d P e.i B.j)
local notation "D₊" => (induction A.r (dualCharacter (μ x)) (dual τ) (dualLie hτ) P e.i A.j)
local notation "X₊" => (joint (I).compact (I).differential)
local notation "ε" => (compact_evaluation P e.i A.j A.r (dualCharacter (μ x)) (dual τ) (dualLie hτ))
local notation "χ" => (halfTrace A.r (A.t a) - (μ x) a - ω)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "D₋" => (induction B.r (dualCharacter (μ x)) (dual τ) (dualLie hτ) P e.i B.j)
local notation "D₂" =>
  (induction B.r (dualCharacter (dualCharacter (μ x))) (dual (dual τ))
    (dualLie (contragredient hτ)) P e.i B.j)
local notation "ε₂" =>
  (compact_evaluation P e.i B.j B.r (dualCharacter (dualCharacter (μ x)))
    (dual (dual τ)) (dualLie (contragredient hτ)))
local notation "χ₂" => (halfTrace B.r (B.t (-a)) - dualCharacter (μ x) (-a) - ω)


variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {κ : Representation ℂ K W}
  {σ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V} {δ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ W}
  {q₀ : IntertwiningMap (ρ.comp e.i) τ} {q₁ : IntertwiningMap (κ.comp e.i) τ}

set_option maxHeartbeats 4200000 in
/-- The long image and the universal property of the quotient hold in
compact realizations with ordinary exponent comparison.

Blueprint: harish_chandra.compact_ordinary
-/
theorem compact_ordinary (ho : Opposite A B a)
    (hν : ∀ h Z, μ x (Q.adjoint h Z) = μ x Z) (hν₀ : ∀ U, μ x (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (hb : ExcludesRay ((D₊).differential (e.b a)) ((D₊).differential '' A.positiveDirections a)
      χ (LinearMap.ker (ε).toLinearMap))
    (he : OppositeExponents (I).compatible (B.positiveDirections (-a))
      (A.positiveDirections a) (e.b a) χ)
    (hb₂ : ExcludesRay ((D₂).differential (e.b (-a)))
      ((D₂).differential '' B.positiveDirections (-a)) χ₂ (LinearMap.ker (ε₂).toLinearMap))
    (he₂ : OppositeExponents (D₋).compatible (A.positiveDirections (- -a))
      (B.positiveDirections (-a)) (e.b (-a)) χ₂)
    (h : IsCompactFamily P A.j A.r μ (fun _ ↦ d) σ q₀)
    (h' : IsCompactFamily P B.j B.r μ (fun _ ↦ d) δ q₁)
    (T : Hom ρ (σ x) κ (δ x)) (hn : T ≠ 0) :
    IsGreatest {S : Subrepresentation (joint ρ (σ x)) | S ≠ ⊤} (T.ker _ _) ∧
    IsLeast {S : Subrepresentation (joint κ (δ x)) | S ≠ ⊥} (T.range _ _) ∧
    (T.range _ _).toRepresentation.IsIrreducible ∧
    (∀ U : Hom ρ (σ x) κ (δ x), ∃! z : ℂ, U = z • T) ∧
    IsHarishChandraModule P ρ (σ x) ∧
    harishChandra P (GK.submodule (X := ofActions (h'.compatible x)) (T.range _ _)) ∧
    ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
      (π : Representation ℂ (FreeMonoid (K ⊕ g)) Z), π.IsIrreducible →
      ∀ f : IntertwiningMap (joint ρ (σ x)) π, Function.Surjective f →
        ∃! α : Representation.Equiv π (T.range _ _).toRepresentation,
          ∀ v, (α (f v)).val = T v := by
  have he' : Nonempty (Representation.Equiv (joint ρ (σ x)) X₊) := by
    rw [GK.joint_eq]
    obtain ⟨α,_⟩ := h.equiv A.sum x
    exact ⟨α⟩
  obtain ⟨α⟩ := he'
  obtain ⟨β,_⟩ := h'.equiv B.sum x
  let L := transport α β 1 T
  obtain ⟨hk,hs,hl⟩ := ordinary_comparison A B (μ x) hτ ho hν hν₀ had hω hb he hb₂ he₂ L
    (transport_nonzero α β one_ne_zero hn)
  obtain ⟨hk',hs',hi,hu⟩ := transfer_line α.symm β.symm L hk hs hl T hn
  have ha := admissible_of_evaluation (L := P.group) e.i
    (regular_restriction e.i e.pull e.point) Q.reductive had q₀.toLinearMap
    (q₀.isIntertwining _ _) h.separates
  exact ⟨hk',hs',hi,hu,harish_chandra_of_greatest (h.compatible x) ha _ hk',
    harish_chandra_range (h.compatible x) ha (ofActions (h'.compatible x)) T hk',
    by
      intro Z _ _ π hirr f hf
      exact equiv_range_of_simple_quotient T hk' f hf⟩

end Langlands.HarishChandra.Parabolic

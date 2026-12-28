import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.ChamberNormalization
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicBlocks
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.AlgebraicProduct

/-! # Increasing products and the image of the long operator -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet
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
local notation "I" => (Parabolic.induction A.r ν τ d P e.i A.j)
local notation "O" => (Parabolic.induction B.r ν τ d P e.i B.j)
local notation "D₊" => (Parabolic.induction A.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i A.j)
local notation "X₊" => (joint (I).compact (I).differential)
local notation "ε" => (compact_evaluation P e.i A.j A.r (dualCharacter ν) (dual τ) (dualLie hτ))
local notation "χ" => (halfTrace A.r (A.t a) - ν a - ω)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "D₋" => (Parabolic.induction B.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i B.j)
local notation "D₂" =>
  (Parabolic.induction B.r (dualCharacter (dualCharacter ν)) (dual (dual τ))
    (dualLie (contragredient hτ)) P e.i B.j)
local notation "ε₂" =>
  (compact_evaluation P e.i B.j B.r (dualCharacter (dualCharacter ν))
    (dual (dual τ)) (dualLie (contragredient hτ)))
local notation "χ₂" => (halfTrace B.r (B.t (-a)) - dualCharacter ν (-a) - ω)

local notation "χ₀" => (ν (-a) + halfTrace B.r (B.t (-a)) + -ω)

variable {Ω J ι L : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup L] [Module ℝ L]
  {V : J → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {ρ : ∀ i, Representation ℂ K (V i)}
  {σ : ∀ i, Ω → g →ₗ⁅ℂ⁆ Module.End ℂ (V i)}

set_option maxHeartbeats 3600000 in
/-- Coherent normalization and the long image for arbitrary split
parabolic pairs. Only the adjacent intervals need regular specializations
detected by the ordinary eigenforms.

Blueprint: unitary_shimura.algebraic_factorization
-/
theorem algebraic_factorization (ho : Opposite A B a)
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (hb : ExcludesRay ((D₊).differential (e.b a)) ((D₊).differential '' A.positiveDirections a)
      χ (LinearMap.ker (ε).toLinearMap))
    (hp : HasLeadingPairing (I).compatible e.i (A.positiveDirections a) (e.b a) χ)
    (hb₂ : ExcludesRay ((D₂).differential (e.b (-a)))
      ((D₂).differential '' B.positiveDirections (-a)) χ₂ (LinearMap.ker (ε₂).toLinearMap))
    (hp₂ : HasLeadingPairing (D₋).compatible e.i (B.positiveDirections (-a)) (e.b (-a)) χ₂)
    {u : Type*} [LieRing u] [LieAlgebra ℂ u] (ι₀ : u →ₗ⁅ℂ⁆ p)
    (hz : power (Set.range ((action B.r ν d).comp ι₀)) 1 ≠ ⊤)
    (γ : ι → Module.Dual ℝ L) (hγ : Function.Injective γ) (y₀ : L) (hy₀ : ∀ t, γ t y₀ = 1)
    (C : J → Finset ι) (hC : Function.Injective C)
    (hx : ∀ i, ∃ y, (∀ t, γ t y ≠ 0) ∧ (∀ t, t ∈ C i ↔ γ t y < 0))
    (hy : ∀ y, (∀ t, γ t y ≠ 0) → ∃ i, ∀ t, t ∈ C i ↔ γ t y < 0)
    (s t : J) (hs₀ : C s = ∅) (ht : C t = Finset.univ)
    (R : Subalgebra ℂ (Ω → ℂ)) (S : Set Ω) (x : Ω)
    (α : Representation.Equiv (joint (ρ s) (σ s x)) X₊)
    (β : Representation.Equiv (joint (ρ t) (σ t x)) (O).obj.ρ)
    (hr : ∀ i, P.group.IsRational (ρ i)) (ha : ∀ i, P.group.FiniteMultiplicities (ρ i))
    (hd : ∀ l ∈ R, (∀ z ∈ S, l z = 0) → l x = 0)
    (hs : ∀ i, ∀ z ∈ S, (joint (ρ i) (σ i z)).IsIrreducible)
    (hstep : ∀ i j, C i ⊆ C j → (C j \ C i).card = 1 →
      ∃ T : Hom (ρ i) (σ i x) (ρ j) (σ j x), IsRegularSpecialization R S x (σ i) (σ j) T ∧
        Set.InjOn T.toLinearMap.dualMap (eigenforms (joint (ρ j) (σ j x))
          (Set.range fun X ↦ FreeMonoid.of (.inr (B.j (ι₀ X))))
          (FreeMonoid.of (.inr (e.b (-a)))) χ₀ : Set _)) :
    ∃ D : ∀ i j, Hom (ρ i) (σ i x) (ρ j) (σ j x),
      (∀ i j, C i ⊆ C j → D i j ≠ 0 ∧ IsRegularSpecialization R S x (σ i) (σ j) (D i j) ∧
        ∀ U : Hom (ρ i) (σ i x) (ρ j) (σ j x), IsRegularSpecialization R S x (σ i) (σ j) U →
          ∃! c : ℂ, U = c • D i j) ∧
      (∀ i, D i i = IntertwiningMap.id _) ∧
      (∀ i j k, C i ⊆ C j → C j ⊆ C k → D i k = (D j k).comp (D i j)) ∧
      (∀ (F : ℕ → J) (n : ℕ), (∀ i < n, C (F i) ⊆ C (F (i+1))) →
        D (F 0) (F n) = string D F n) ∧
      let T := transport α β 1 (D s t)
      T ≠ 0 ∧ IsGreatest {U : Subrepresentation X₊ | U ≠ ⊤} (T.ker _ _) ∧
        (T.range _ _).toRepresentation.IsIrreducible ∧
        ∀ L : IntertwiningMap X₊ (O).obj.ρ, ∃! z : ℂ, L = z • T := by
  have hw (v : E) : d (-a) v = (-ω) • v := by rw [map_neg,LinearMap.neg_apply,hω,neg_smul]
  have he := B.evaluation_eigenform ν hτ hν hν₀ hw ι₀ hz
  have he' := eigenforms_of_injection β.toIntertwiningMap
    (pullback_of_surjective _ β.surjective) he
  obtain ⟨D,hD,hi,hm⟩ := chamber_normalization γ hγ y₀ hy₀ P.reductive hr ha
    C hC hx hy s t hs₀ ht hstep he' hd hs
  refine ⟨D,fun i j hij ↦ ?_,hi,hm,increasing_string D C hi hm,?_⟩
  · obtain ⟨h₁,h₂,_,h₃⟩ := hD i j hij
    exact ⟨h₁,h₂,h₃⟩
  · have hst : C s ⊆ C t := by rw [hs₀]; exact Finset.empty_subset _
    exact algebraic_product A B ν hτ ho hν hν₀ had hω hb hp hb₂ hp₂ ι₀ hz α β (D s t)
      (hD s t hst).2.2.1

end Langlands.RealCoveringGroups.StandardIntegral

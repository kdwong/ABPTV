import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardSpace
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.CompactComparison
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.AlgebraicProduct

/-! # Factorization in several variables and the long image -/

noncomputable section

open RootPairing TauCeti LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K l g E : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  [(joint τ d).IsIrreducible]
  {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
  {ν : Ω → LieCharacter ℂ l} {a : l} {o w : Ω}

variable {ι₀ X Y : Type*} [Fintype ι₀]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι₀ ℝ X Y} [P₀.IsCrystallographic] [P₀.IsReduced] [P₀.flip.IsReduced]
  {b : P₀.Base} {R : Set ι₀} [Fintype R] {ξ : X} {x : X →ₗ[ℝ] ℝ}
variable {J ι L : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup L] [Module ℝ L]
  {V : J → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {ρ : ∀ i, Representation ℂ K (V i)}
  {σ : ∀ i, Ω → g →ₗ⁅ℂ⁆ Module.End ℂ (V i)}

  {p : J → Type*} [∀ i, LieRing (p i)] [∀ i, LieAlgebra ℂ (p i)]
  {q : ∀ i, IntertwiningMap ((ρ i).comp e.i) τ}
  (s t : J) (A : ∀ i, Splitting e (p i))
  (hτ : IsGKModule Q τ d) {ω : ℂ}

set_option quotPrecheck false
local notation "I" => (Parabolic.induction (A s).r (ν o) τ d P e.i (A s).j)
local notation "D₊" => (Parabolic.induction (A s).r (dualCharacter (ν o)) (dual τ) (dualLie hτ) P e.i (A s).j)
local notation "ε" => (compact_evaluation P e.i (A s).j (A s).r (dualCharacter (ν o)) (dual τ) (dualLie hτ))
local notation "χ" => (halfTrace (A s).r ((A s).t a) - (ν o) a - ω)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "D₋" => (Parabolic.induction (A t).r (dualCharacter (ν o)) (dual τ) (dualLie hτ) P e.i (A t).j)
local notation "D₂" =>
  (Parabolic.induction (A t).r (dualCharacter (dualCharacter (ν o))) (dual (dual τ))
    (dualLie (contragredient hτ)) P e.i (A t).j)
local notation "ε₂" =>
  (compact_evaluation P e.i (A t).j (A t).r (dualCharacter (dualCharacter (ν o)))
    (dual (dual τ)) (dualLie (contragredient hτ)))
local notation "χ₂" => (halfTrace (A t).r ((A t).t (-a)) - dualCharacter (ν o) (-a) - ω)


local notation "χ₀" => (ν o (-a) + halfTrace (A t).r ((A t).t (-a)) + -ω)

set_option maxHeartbeats 5600000 in
/-- A coherent choice on every increasing interval. For the long
interval it generates the entire space of morphisms and realizes
the universal irreducible quotient, including at reducibility points.

Blueprint: unitary_shimura.standard_space_image
-/
theorem standard_space_image
    (ho : Opposite (A s) (A t) a)
    (hν : ∀ h Z, ν o (Q.adjoint h Z) = ν o Z) (hν₀ : ∀ U, ν o (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (hb : ExcludesRay ((D₊).differential (e.b a)) ((D₊).differential '' (A s).positiveDirections a)
      χ (LinearMap.ker (ε).toLinearMap))
    (hp : HasLeadingPairing (I).compatible e.i ((A s).positiveDirections a) (e.b a) χ)
    (hb₂ : ExcludesRay ((D₂).differential (e.b (-a)))
      ((D₂).differential '' (A t).positiveDirections (-a)) χ₂ (LinearMap.ker (ε₂).toLinearMap))
    (hp₂ : HasLeadingPairing (D₋).compatible e.i ((A t).positiveDirections (-a)) (e.b (-a)) χ₂)
    {r : Type*} [LieRing r] [LieAlgebra ℂ r] (i₀ : r →ₗ⁅ℂ⁆ p t)
    (hz : power (Set.range ((action (A t).r (ν o) d).comp i₀)) 1 ≠ ⊤)
    (hξ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ξ))
    (hd : ∀ i, b.IsPos i → 0 ≤ x (P₀.root i))
    (hd' : ∀ i ∈ b.support, i ∉ R → 0 < x (P₀.root i))
    (γ : ι → Module.Dual ℝ L) (hγ : Function.Injective γ) (y₀ : L) (hy₀ : ∀ t, γ t y₀ = 1)
    (C : J → Finset ι) (hC : Function.Injective C)
    (hx : ∀ i, ∃ y, (∀ t, γ t y ≠ 0) ∧ (∀ t, t ∈ C i ↔ γ t y < 0))
    (hy : ∀ y, (∀ t, γ t y ≠ 0) → ∃ i, ∀ t, t ∈ C i ↔ γ t y < 0)
    (hs₀ : C s = ∅) (ht : C t = Finset.univ)
    (hl : IsGradingLine e a (fun t : ℂ ↦ ν (t • w)))
    (haff : ∀ Y, ∃ f : Module.Dual ℂ Ω, ∀ z, ν z Y - ν 0 Y = f z)
    (hop : ∀ i, ∃ j c, Opposite (A i) (A j) c)
    (h : ∀ i, IsCompactFamily P (A i).j (A i).r ν (fun _ ↦ d) (σ i) (q i))
    (hst : ∀ i j, C i ⊆ C j → (C j \ C i).card = 1 →
      Nonempty (AdjacentStages P Q τ d b R ξ x (ρ i) (σ i) (ρ j) (σ j) o w
        (Set.range fun X ↦ FreeMonoid.of (.inr ((A t).j (i₀ X))))
        (FreeMonoid.of (.inr (e.b (-a)))) χ₀)) :
    ∃ D : ∀ i j, Hom (ρ i) (σ i o) (ρ j) (σ j o),
      (∀ i j, C i ⊆ C j → D i j ≠ 0 ∧ IsRegularAlong w o (σ i) (σ j) (D i j) ∧
        ∀ U : Hom (ρ i) (σ i o) (ρ j) (σ j o), IsRegularAlong w o (σ i) (σ j) U →
          ∃! c : ℂ, U = c • D i j) ∧
      (∀ i, D i i = IntertwiningMap.id _) ∧
      (∀ i j k, C i ⊆ C j → C j ⊆ C k → D i k = (D j k).comp (D i j)) ∧
      (∀ (F : ℕ → J) (n : ℕ), (∀ i < n, C (F i) ⊆ C (F (i+1))) →
        D (F 0) (F n) = string D F n) ∧
      (∃ (S : Set Ω) (F : ∀ i j, Ω → (ρ i).IntertwiningMap (ρ j)),
        (∀ y, ∀ f ∈ Algebra.adjoin ℂ (Set.range fun b : Module.Dual ℂ Ω ↦ (b : Ω → ℂ)),
          (∀ z ∈ S, f z = 0) → f y = 0) ∧ IsRationalCocycle σ S F ∧
        ∀ i j, C i ⊆ C j →
          HasOperatorValue (Algebra.adjoin ℂ (Set.range fun b : Module.Dual ℂ Ω ↦ (b : Ω → ℂ)))
            S o (F i j) (Hom.group (D i j))) ∧
      let T := D s t
      IsGreatest {S : Subrepresentation (joint (ρ s) (σ s o)) | S ≠ ⊤} (T.ker _ _) ∧
      IsLeast {S : Subrepresentation (joint (ρ t) (σ t o)) | S ≠ ⊥} (T.range _ _) ∧
      (T.range _ _).toRepresentation.IsIrreducible ∧
      (∀ U : Hom (ρ s) (σ s o) (ρ t) (σ t o), ∃! z : ℂ, U = z • T) ∧
      IsHarishChandraModule P (ρ s) (σ s o) ∧
      harishChandra P (GK.submodule (X := ofActions ((h t).compatible o)) (T.range _ _)) ∧
      ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
        (π : Representation ℂ (FreeMonoid (K ⊕ g)) Z), π.IsIrreducible →
        ∀ f : IntertwiningMap (joint (ρ s) (σ s o)) π, Function.Surjective f →
          ∃! α : Representation.Equiv π (T.range _ _).toRepresentation,
            ∀ v, (α (f v)).val = T v := by
  have hw (v : E) : d (-a) v = (-ω) • v := by rw [map_neg,LinearMap.neg_apply,hω,neg_smul]
  have he := (A t).evaluation_eigenform (ν o) hτ hν hν₀ hw i₀ hz
  obtain ⟨β,_⟩ := (h t).equiv (A t).sum o
  have he' := eigenforms_of_injection β.toIntertwiningMap
    (pullback_of_surjective _ β.surjective) he
  obtain ⟨D,hD,hi,hm,_,hf,hc⟩ := standard_space hτ had hξ hd hd' γ hγ y₀ hy₀ C hC hx hy
    s t hs₀ ht A ho hl haff hop h hst he'
  have hn := (hD s t (by rw [hs₀]; exact Finset.empty_subset _)).1
  exact ⟨D,hD,hi,hm,hf,hc,
    compact_comparison (A s) (A t) hτ ho hν hν₀ had hω hb hp hb₂ hp₂ (h s) (h t) (D s t) hn⟩

end Langlands.RealCoveringGroups.StandardIntegral

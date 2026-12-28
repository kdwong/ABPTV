import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.GenericNormalization
import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericRegion
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.AdjacentStages
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicBlocks

/-! # Standard operators on the full affine space -/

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
  [HasCentralRadical ℂ P.group.Lie]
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
  {N : Set (FreeMonoid (K ⊕ g))} {u : FreeMonoid (K ⊕ g)} {χ : ℂ}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 4800000 in
/-- Neither a choice of a wall crossing operator nor generic
simplicity is required among the hypotheses.

Blueprint: unitary_shimura.standard_space
-/
theorem standard_space
    (hτ : IsGKModule Q τ d) (had : Q.group.FiniteMultiplicities τ)
    (hξ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ξ))
    (hd : ∀ i, b.IsPos i → 0 ≤ x (P₀.root i))
    (hd' : ∀ i ∈ b.support, i ∉ R → 0 < x (P₀.root i))
    (γ : ι → Module.Dual ℝ L) (hγ : Function.Injective γ) (y₀ : L) (hy₀ : ∀ t, γ t y₀ = 1)
    (C : J → Finset ι) (hC : Function.Injective C)
    (hx : ∀ i, ∃ y, (∀ t, γ t y ≠ 0) ∧ (∀ t, t ∈ C i ↔ γ t y < 0))
    (hy : ∀ y, (∀ t, γ t y ≠ 0) → ∃ i, ∀ t, t ∈ C i ↔ γ t y < 0)
    (s t : J) (hs₀ : C s = ∅) (ht : C t = Finset.univ)
    (A : ∀ i, Splitting e (p i)) (ho : Opposite (A s) (A t) a)
    (hl : IsGradingLine e a (fun t : ℂ ↦ ν (t • w)))
    (haff : ∀ Y, ∃ f : Module.Dual ℂ Ω, ∀ z, ν z Y - ν 0 Y = f z)
    (hop : ∀ i, ∃ j c, Opposite (A i) (A j) c)
    (h : ∀ i, IsCompactFamily P (A i).j (A i).r ν (fun _ ↦ d) (σ i) (q i))
    (hst : ∀ i j, C i ⊆ C j → (C j \ C i).card = 1 →
      Nonempty (AdjacentStages P Q τ d b R ξ x (ρ i) (σ i) (ρ j) (σ j) o w N u χ))
    (he : eigenforms (joint (ρ t) (σ t o)) N u χ ≠ ⊥) :
    ∃ D : ∀ i j, Hom (ρ i) (σ i o) (ρ j) (σ j o),
      (∀ i j, C i ⊆ C j → D i j ≠ 0 ∧ IsRegularAlong w o (σ i) (σ j) (D i j) ∧
        ∀ U : Hom (ρ i) (σ i o) (ρ j) (σ j o), IsRegularAlong w o (σ i) (σ j) U →
          ∃! c : ℂ, U = c • D i j) ∧
      (∀ i, D i i = IntertwiningMap.id _) ∧
      (∀ i j k, C i ⊆ C j → C j ⊆ C k → D i k = (D j k).comp (D i j)) ∧
      (∀ i j, C i ⊆ C j → Set.InjOn (D i j).toLinearMap.dualMap
        (eigenforms (joint (ρ j) (σ j o)) N u χ : Set _)) ∧
      (∀ (F : ℕ → J) (n : ℕ), (∀ i < n, C (F i) ⊆ C (F (i+1))) →
        D (F 0) (F n) = string D F n) ∧
      (∃ (S : Set Ω) (F : ∀ i j, Ω → (ρ i).IntertwiningMap (ρ j)),
        (∀ y, ∀ f ∈ Algebra.adjoin ℂ (Set.range fun b : Module.Dual ℂ Ω ↦ (b : Ω → ℂ)),
          (∀ z ∈ S, f z = 0) → f y = 0) ∧ IsRationalCocycle σ S F ∧
        ∀ i j, C i ⊆ C j →
          HasOperatorValue (Algebra.adjoin ℂ (Set.range fun b : Module.Dual ℂ Ω ↦ (b : Ω → ℂ)))
            S o (F i j) (Hom.group (D i j))) := by
  have ha (i) := admissible_of_evaluation (L := P.group) e.i
    (regular_restriction e.i e.pull e.point) Q.reductive had (q i).toLinearMap
    ((q i).isIntertwining _ _) (h i).separates
  have hs (i) : IsGenericAlong w {z | (joint (ρ i) (σ i z)).IsIrreducible} := by
    obtain ⟨j,c,hc⟩ := hop i
    exact IsCompactFamily.simple_region hl ho haff (h i) hc hτ had
  obtain ⟨D,hD,hi,hm,hc⟩ := generic_normalization γ hγ y₀ hy₀ P.reductive
    (fun i ↦ ((h i).compatible o).1) ha C hC hx hy s t hs₀ ht
    (fun i j hij h₁ ↦ by
      obtain ⟨F⟩ := hst i j hij h₁
      obtain ⟨T,hT,hr⟩ := F.operator hξ hd hd' hτ had (ha j)
      exact ⟨T,hr,hT⟩) he hs
  refine ⟨D,fun i j hij ↦ ?_,hi,hm,fun i j hij ↦ (hD i j hij).2.2.1,
    increasing_string D C hi hm,hc⟩
  obtain ⟨hn,hr,_,hu⟩ := hD i j hij
  exact ⟨hn,hr,hu⟩

end Langlands.RealCoveringGroups.StandardIntegral

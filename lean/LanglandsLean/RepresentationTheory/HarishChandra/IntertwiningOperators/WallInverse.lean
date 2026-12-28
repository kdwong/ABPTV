import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WallDenominator
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.HasMultiple
import LanglandsLean.RepresentationTheory.HarishChandra.Families.RationalTransition

/-! # Inverses of one-parameter families at distinct walls -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
local notation "𝓟" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ Ω ↦ (b : Ω → ℂ)))
local notation "𝓛" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ ℂ ↦ (b : ℂ → ℂ)))

variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
  {L : Dual ℂ Ω} {w x : Ω} {p : Ω → ℂ} {D : Set ℂ} {S : Set Ω}
  {A : ℂ → ρ.IntertwiningMap τ}

/-- Even if the rank drops at the wall, the generic inverse has
denominators cancellable modulo every polynomial not vanishing
identically on that wall.

Blueprint: harish_chandra.wall_inverse
-/
theorem wall_inverse (hG : G.IsReductive) (hr : G.IsRational ρ) (ht : G.IsRational τ)
    (hv : G.FiniteMultiplicities ρ) (hu : G.FiniteMultiplicities τ)
    (hw : L w = 1) (hp : p ∈ 𝓟) (hn : ∃ y, L y = L x ∧ p y ≠ 0)
    (hD : D.Infinite) (hS : ∀ z ∈ S, L z ∈ D)
    (hA : HasOperatorValue 𝓛 D (L x) A (A (L x)))
    (hi : ∀ t ∈ D, Function.Bijective (A t)) :
    ∃ B : Ω → τ.IntertwiningMap ρ, (∀ z ∈ S, ∀ v, B z (A (L z) v) = v) ∧
      ∀ v (f : Dual ℂ V), HasMultiple 𝓟 S x p 1 (fun z ↦ f (B z v)) := by
  classical
  let C : ℂ → τ.IntertwiningMap ρ := fun t ↦
    if h : t ∈ D then ((A t).ofBijective (hi t h)).symm.toIntertwiningMap else 0
  have hc (t) (h : t ∈ D) (v) : A t (C t v) = v := by
    dsimp only [C]
    rw [dif_pos h]
    exact ((A t).ofBijective (hi t h)).apply_symm_apply v
  refine ⟨C ∘ L,fun z hz v ↦ (hi _ (hS z hz)).1 (hc _ (hS z hz) _),fun v f ↦ ?_⟩
  have hi₀ : HasOperatorValue 𝓛 D (L x) (fun _ ↦ IntertwiningMap.id ρ)
      (IntertwiningMap.id ρ) := HasOperatorValue.identity
  obtain ⟨t,_,h⟩ := hA.rational_transition hi₀ hG hr ht hv hu hv
    (zero_on_infinite_line hD (L x)) (fun t h ↦ (hi t h).1) hc v f
  obtain ⟨d,hd,b,hb,hs,he,_⟩ := h
  exact ⟨d ∘ L,wall_denominator hw hp hn hd hs,b ∘ L,polynomial_pullback L b hb,
    fun z hz ↦ (he _ (hS z hz)).trans (one_mul _).symm⟩

end Langlands.HarishChandra

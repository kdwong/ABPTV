import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.RationalInduction
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.LineSpecialization
import LanglandsLean.RepresentationTheory.HarishChandra.Families.LineAction
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.WordGenerators

/-! # Intertwining maps at singular induction parameters -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Representation

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g V E : Type*} [Group K] [Group H]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {G : ComplexAffineGroup H} {τ : Representation ℂ H E}

set_option maxHeartbeats 1050000 in
/-- Rational ratios on any infinite subset of a line containing one
simple parameter give a nonzero map at each finitely generated fiber.

Blueprint: harish_chandra.specialize_induction
-/
theorem specialize_induction
    (i : H →* K) (hi : ∀ f, P.group.Regular f → G.Regular (f ∘ i))
    (hG : G.IsReductive) (ha : G.FiniteMultiplicities τ)
    (q : V →ₗ[ℂ] E) (hk : ∀ k v, q (ρ (i k) v) = τ k (q v))
    (hsep : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0)
    (ν : ℂ → LieCharacter ℂ l) (hν : ∀ Y, ∃ a : Module.Dual ℂ ℂ, ∀ z, ν z Y - ν 0 Y = a z)
    (d : l →ₗ⁅ℂ⁆ Module.End ℂ E)
    (j : p →ₗ⁅ℂ⁆ g) (r : p →ₗ⁅ℂ⁆ l) (hs : ∀ X, ∃ Y Z, X = j Y + P.embedding Z)
    (σ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V) (hσ : ∀ z, IsGKModule P ρ (σ z))
    (hq : ∀ z Y v, q (σ z (j Y) v) = action r (ν z) d Y (q v))
    (j' : p' →ₗ⁅ℂ⁆ g) (r' : p' →ₗ⁅ℂ⁆ l) (hs' : ∀ X, ∃ Y Z, X = j' Y + P.embedding Z)
    (δ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V) (hδ : ∀ z, IsGKModule P ρ (δ z))
    (hq' : ∀ z Y v, q (δ z (j' Y) v) = action r' (ν z) d Y (q v))
    (S : Set ℂ) (z₀ : ℂ) (hz : z₀ ∈ S) [(joint ρ (σ z₀)).IsIrreducible]
    (A : ℂ → ρ.IntertwiningMap ρ) (hA : ∀ z ∈ S, ∀ X v, A z (σ z X v) = δ z X (A z v))
    (u : V) (f : Module.Dual ℂ V) (hf : ∀ z ∈ S, f (A z u) ≠ 0)
    (hS : S.Infinite) (x : ℂ) (hx : IsFinitelyGeneratedLieAction (σ x)) :
    let R := Algebra.adjoin ℂ (Set.range (fun a : Module.Dual ℂ ℂ ↦ (a : ℂ → ℂ)))
    ∃ (b : Polynomial ℂ) (m : ℕ) (B : Hom ρ (σ x) ρ (δ x)),
      b.eval z₀ ≠ 0 ∧ B ≠ 0 ∧ ∀ v (l : Module.Dual ℂ V), HasRegularValue R (S \ {x}) x
        (fun z ↦ b.eval z / (f (A z u) * (z-x)^m) * l (A z v)) (l (B v)) := by
  obtain ⟨F, hu, hF⟩ := word_generators ρ hx u
  have hadm := admissible_of_evaluation (L := P.group) i hi hG ha q hk hsep
  let T := fun z (h : z ∈ S) ↦ mkHom (ρ := ρ) (τ := ρ) (σ := σ z) (δ := δ z)
    (A z).toLinearMap ((A z).isIntertwining _ _) (hA z h)
  have hn : A z₀ u ≠ 0 := fun h ↦ hf z₀ hz (by rw [h, map_zero])
  exact line_specialization P.reductive (hσ z₀).1 hadm hS hz x
    (fun z ↦ joint ρ (σ z)) (fun z ↦ joint ρ (δ z))
    (polynomial_action j r ν d σ hσ hs q hsep hq hν)
    (polynomial_action j' r' ν d δ hδ hs' q hsep hq' hν)
    (finite_line_action j r ν d σ hσ hs q hsep hq hν) A
    (fun z h ↦ (T z h).isIntertwining _ _) (fun z ↦ f (A z u)) hf
    (rational_induction i hi hG ha q hk hsep ν hν d j r hs σ hσ hq j' r' hs' δ hδ hq'
      S z₀ hz A hA u f (hf z₀ hz))
    (fun a : F ↦ a.val) hF ⟨⟨u, hu⟩, hn⟩

end Langlands.HarishChandra.Parabolic

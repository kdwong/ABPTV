import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.AlgebraicSpecialization
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.GeneratorNormalization

/-! # A nonzero specialization of a rational intertwining family -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module Polynomial

namespace Langlands.HarishChandra

local notation "R" => Algebra.adjoin ℂ (Set.range (fun l : Dual ℂ ℂ ↦ (l : ℂ → ℂ)))

variable {K V D ι : Type*} [Group K] [Monoid D] [Fintype ι]
  [AddCommGroup V] [Module ℂ V] {G : ComplexAffineGroup K}
  {ρ : Representation ℂ K V} (hG : G.IsReductive) (hr : G.IsRational ρ)
  (ha : G.FiniteMultiplicities ρ)

include hG hr ha

set_option maxHeartbeats 600000 in
/-- A family determined up to rational ratios on a spectral line
gives a nonzero map at each finitely generated specialization.

Blueprint: harish_chandra.line_specialization
-/
theorem line_specialization {S : Set ℂ} {z₀ : ℂ} (hS : S.Infinite) (h₀ : z₀ ∈ S) (x : ℂ)
    (π σ : ℂ → Representation ℂ D V)
    (hπ : ∀ d v (f : Dual ℂ V), (fun z ↦ f (π z d v)) ∈ R)
    (hσ : ∀ d v (f : Dual ℂ V), (fun z ↦ f (σ z d v)) ∈ R)
    (hu : ∀ d v, ∃ U : Submodule ℂ V, Module.Finite ℂ U ∧ ∀ z, π z d v ∈ U)
    (A : ℂ → ρ.IntertwiningMap ρ)
    (hA : ∀ z ∈ S, ∀ d v, A z (π z d v) = σ z d (A z v))
    (c : ℂ → ℂ) (hc : ∀ z ∈ S, c z ≠ 0)
    (hrel : ∀ v (f : Dual ℂ V), ∃ p ∈ R, ∃ q ∈ R, p z₀ ≠ 0 ∧
      ∀ z ∈ S, p z * f (A z v) = q z * c z)
    (u : ι → V) (hgen : Submodule.span ℂ (Set.range fun a : D × ι ↦ π x a.1 (u a.2)) = ⊤)
    (hne : ∃ i, A z₀ (u i) ≠ 0) :
    ∃ (p : Polynomial ℂ) (m : ℕ) (B : (π x).IntertwiningMap (σ x)),
      p.eval z₀ ≠ 0 ∧ B ≠ 0 ∧ ∀ v (f : Dual ℂ V), HasRegularValue R (S \ {x}) x
        (fun z ↦ p.eval z / (c z * (z-x)^m) * f (A z v)) (f (B v)) := by
  obtain ⟨p, m, hp, hreg, i, g, a, hval, ha'⟩ :=
    generator_normalization hG hr ha h₀ A c hc hrel u hne x
  let T : ℂ → ρ.IntertwiningMap ρ := fun z ↦ (p.eval z / (c z * (z-x)^m)) • A z
  have hT (z) (hz : z ∈ S \ {x}) (d) (v) : T z (π z d v) = σ z d (T z v) := by
    let r := p.eval z / (c z * (z-x)^m)
    change r • A z (π z d v) = σ z d (r • A z v)
    rw [map_smul, hA z hz.1]
  obtain ⟨B, ⟨hb, hn⟩, _⟩ := algebraic_specialization hG hr ha R (S \ {x}) x π σ hπ hσ
    T hT u hgen hreg (zero_on_infinite_line (hS.sdiff (Set.finite_singleton x)) x) hu
  refine ⟨p, m, B, hp, hn i g a hval ha', fun v f ↦ (hb v f).congr fun z _ ↦ ?_⟩
  change f ((p.eval z / (c z * (z-x)^m)) • A z v) = _
  rw [map_smul, smul_eq_mul]

end Langlands.HarishChandra

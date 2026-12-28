import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteProjection
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.ExtremalProjection
import LanglandsLean.RepresentationTheory.HarishChandra.Families.ProjectedEquations

/-! # Regular coefficient ratios at a reducible parameter -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module

namespace Langlands.HarishChandra

variable {K V Ω D : Type*} [Group K] [Monoid D] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}

set_option maxHeartbeats 850000 in
/-- The simple head and socle give a denominator nonzero at a possibly
reducible point of a parameter space of arbitrary dimension.

Blueprint: harish_chandra.standard_ratios
-/
theorem standard_ratios (hG : G.IsReductive) (h : G.IsRational ρ)
    (ha : G.FiniteMultiplicities ρ) (R : Subalgebra ℂ (Ω → ℂ)) (S : Set Ω) (x : Ω)
    (π σ : Ω → Representation ℂ D V)
    (hπ : ∀ d v (a : Dual ℂ V), (fun z ↦ a (π z d v)) ∈ R)
    (hσ : ∀ d v (a : Dual ℂ V), (fun z ↦ a (σ z d v)) ∈ R)
    (L : (π x).IntertwiningMap (σ x))
    (hk : IsGreatest {C : Subrepresentation (π x) | C ≠ ⊤} (L.ker _ _))
    (hi : IsLeast {C : Subrepresentation (σ x) | C ≠ ⊥} (L.range _ _))
    (hl : ∀ F : (π x).IntertwiningMap (σ x), ∃! c : ℂ, F = c • L)
    (T : Ω → ρ.IntertwiningMap ρ) (ht : ∀ z ∈ S, ∀ d v, T z (π z d v) = σ z d (T z v))
    (hx : ∀ v, T x v = L v) (u : V) (f : Dual ℂ V) (hf : f (L u) ≠ 0)
    (v : V) (g : Dual ℂ V) :
    ∃ p ∈ R, ∃ q ∈ R, p x ≠ 0 ∧ ∀ z ∈ S, p z * g (T z v) = q z * f (T z u) := by
  obtain ⟨U,hU,hu,hv,r,hr,hc⟩ := finite_projection hG h ha u v
  let j := U.toSubmodule.subtype
  let A := fun z d ↦ r.toLinearMap.comp ((π z d).comp j)
  let B := fun z d ↦ r.toLinearMap.comp ((σ z d).comp j)
  let X := fun z ↦ r.toLinearMap.comp ((T z).toLinearMap.comp j)
  have hX (z) (w : U.toSubmodule) : j (X z w) = T z (j w) := by
    change (r (T z w.val)).val = T z w.val
    rw [← hc,hr]
  have hh (v) : L (j (r v)) = j (r (L v)) := by
    rw [← hx,← hx]
    exact hc _ _
  have h₀ := extremal_projection L hk hi hl j r.toLinearMap hr hh ⟨u,hu⟩ f hf
  have h₁ (d w) (a : Dual ℂ U.toSubmodule) : (fun z ↦ a (A z d w)) ∈ R :=
    hπ d (j w) (a.comp r.toLinearMap)
  have h₂ (d w) (a : Dual ℂ U.toSubmodule) : (fun z ↦ a (B z d w)) ∈ R :=
    hσ d (j w) (a.comp r.toLinearMap)
  have h₃ (z) (hz : z ∈ S) (d w) : X z (A z d w) = B z d (X z w) := by
    change r (T z (r (π z d (j w))).val) = r (σ z d (j (X z w)))
    rw [hc,hr,hX,ht z hz]
  obtain ⟨p,hp,q,hq,hn,he⟩ := projected_equations R S x A B h₁ h₂ ⟨u,hu⟩ (f.comp j) h₀
    X h₃ ⟨v,hv⟩ (g.comp j)
  refine ⟨p,hp,q,hq,hn,fun z hz ↦ ?_⟩
  simpa only [LinearMap.comp_apply,hX] using! he z hz

end Langlands.HarishChandra

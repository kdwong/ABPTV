import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SublevelAnnihilator
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteByTranslates

/-! # Finite compact spectral subspaces for separated modules -/

noncomputable section

open Langlands.RealCoveringGroups
open scoped Classical

namespace Langlands.HarishChandra.Casimir

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {K g ι : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype ι]
variable {P : HarishChandraPair K g} {z : ι → P.group.Lie}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000 in
/-- A finite-dimensional evaluation and integral compact directions suffice.

Blueprint: harish_chandra.finite_sublevel
-/
theorem IsCompactForm.finite_sublevel (hz : IsCompactForm.{v,_,_,_} P z)
    (h : IsGKModule P ρ σ) (hspan : HasIntegralSpan P z)
    (q : V →ₗ[ℂ] E) (hq : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0)
    (b : ℝ) : Module.Finite ℂ (sublevel (fun i ↦ σ (P.embedding (z i))) b) := by
  have := P.finite
  have : Module.Finite ℂ P.group.Lie := Module.Finite.of_injective P.embedding.toLinearMap P.injective
  obtain ⟨S,hS,hs⟩ := hspan
  let M := sublevel (fun i ↦ σ (P.embedding (z i))) b
  let D := σ.comp P.embedding
  have hX : Submodule.span ℂ (Set.range fun i : S ↦ i.val) = ⊤ := by
    rw [show (Set.range fun i : S ↦ i.val) = (S : Set P.group.Lie) from
      Set.ext fun x ↦ ⟨by rintro ⟨i,rfl⟩; exact i.property, fun hx ↦ ⟨⟨x,hx⟩,rfl⟩⟩]
    exact hS
  have ha (i : S) : ∃ L : List ℝ, M ≤ LinearMap.ker (quadraticProduct (D i.val) L) := by
    obtain ⟨hi,t,ht⟩ := hs i.val i.property
    exact hz.sublevel_annihilator h b hi t ht
  obtain ⟨U,hi,hf,hu⟩ := Osborne.finite_map_orbit D M _ hX ha
  exact Orbit.finite_by_translates (σ := D) h.1 h.2.2 q hq M U hi hu

end Langlands.HarishChandra.Casimir

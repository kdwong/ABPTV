import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteSamples
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteMapOrbit

/-! # Finite-dimensionality from a finite space of maps -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Orbit

variable {K V E : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V} {σ : G.Lie → End ℂ V}

set_option backward.isDefEq.respectTransparency false in
/-- Finite evaluation separates a subspace of uniformly finite infinitesimal translates.

Blueprint: harish_chandra.finite_by_translates
-/
theorem finite_by_translates [Module.Finite ℂ G.Lie] (h : G.IsRational ρ)
    (hd : ∀ Y, G.HasDifferential ρ Y (σ Y)) (q : V →ₗ[ℂ] E)
    (hq : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0)
    (M : Submodule ℂ V) (U : Submodule ℂ (M →ₗ[ℂ] V)) (hi : M.subtype ∈ U)
    [Module.Finite ℂ U] (hs : ∀ Y f, f ∈ U → (σ Y).comp f ∈ U) :
    Module.Finite ℂ M := by
  obtain ⟨F,hF⟩ := finite_samples (E := E) h hd
  let A : M →ₗ[ℂ] (F → U →ₗ[ℂ] E) := LinearMap.pi fun g ↦
    ((LinearMap.llcomp ℂ U V E) (q.comp (ρ g.val))).comp U.subtype.flip
  refine Module.Finite.of_injective A ((injective_iff_map_eq_zero A).mpr fun v hv ↦ ?_)
  let S : Set V := {w | ∃ f ∈ U, f v = w}
  have hS (Y) (w) (hw : w ∈ S) : σ Y w ∈ S := by
    obtain ⟨f,hf,rfl⟩ := hw
    exact ⟨_,hs Y f hf,rfl⟩
  have h₀ (g) (hg : g ∈ F) (w) (hw : w ∈ S) : q (ρ g w) = 0 := by
    obtain ⟨f,hf,rfl⟩ := hw
    exact LinearMap.congr_fun (congrFun hv ⟨g,hg⟩) ⟨f,hf⟩
  exact Subtype.ext (hq v.val fun k ↦ hF q S hS h₀ k v.val ⟨_,hi,rfl⟩)

end Langlands.HarishChandra.Orbit

import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteOpenCover
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.UniformDenominator
import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.DifferentiatedCoefficient

/-! # Finite tests on the group for sets stable under its Lie algebra -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Orbit

variable {K V E : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module ℂ E] {G : ComplexAffineGroup K}
  {ρ : Representation ℂ K V} {σ : G.Lie → End ℂ V}

/-- The finite set of translates is independent of the infinitesimally stable set.

Blueprint: harish_chandra.finite_samples
-/
theorem finite_samples [Module.Finite ℂ G.Lie] (h : G.IsRational ρ)
    (hd : ∀ Y, G.HasDifferential ρ Y (σ Y)) :
    ∃ F : Finset K, ∀ (q : V →ₗ[ℂ] E) (S : Set V), (∀ Y v, v ∈ S → σ Y v ∈ S) →
      (∀ g ∈ F, ∀ v ∈ S, q (ρ g v) = 0) → ∀ k, ∀ v ∈ S, q (ρ k v) = 0 := by
  obtain ⟨t,ht,hs⟩ := identity_neighbourhood G
  obtain ⟨F,hF⟩ := principal_cover G t ht
  refine ⟨F,fun q S hS hf k v hv ↦ (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun l ↦ ?_⟩
  obtain ⟨g,hg,hn⟩ := hF k
  let p := (l.comp q).comp (ρ g)
  let A := {a : G.Coord | ∃ w ∈ S, ∀ x, G.point x a = p (ρ x w)}
  have ha (a) (h : a ∈ A) : G.point 1 a = 0 := by
    obtain ⟨w,hw,he⟩ := h
    rw [he,map_one,End.one_apply]
    exact (congrArg l (hf g hg w hw)).trans (map_zero l)
  have hy (Y : G.Lie) (a) (h : a ∈ A) : Y.val a ∈ A := by
    obtain ⟨w,hw,he⟩ := h
    exact ⟨_,hS Y w hw,differentiated_coefficient (hd Y) w p a he⟩
  obtain ⟨a,he⟩ := h.2 v p
  have hh := congrArg (G.point (g⁻¹*k)) (hs A ha hy a ⟨v,hv,he⟩)
  rw [map_mul,map_zero] at hh
  have he' := (mul_eq_zero.mp hh).resolve_left hn
  rw [he] at he'
  simp only [p,LinearMap.comp_apply,← End.mul_apply,← map_mul,mul_inv_cancel_left] at he'
  exact he'

end Langlands.HarishChandra.Orbit

import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RegularFunctions
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularVectors
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.FinitePart

/-! # The inverse translate of a regular vector function -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.regularFunctions

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}

/-- Pointwise inverse translation preserves regularity.

Blueprint: harish_chandra.regular_orbits
-/
theorem inverse_translate (h : G.IsRational ρ) {f : K → V}
    (hf : f ∈ regularFunctions G V) :
    (fun k ↦ ρ k⁻¹ (f k)) ∈ regularFunctions G V := by
  obtain ⟨n,v,l,he,_⟩ := finite_expansion f hf.1 0
  have eq : (fun k ↦ ρ k⁻¹ (f k)) = ∑ i, (fun k ↦ l i (f k) • ρ k⁻¹ (v i)) := by
    funext k
    simp only [Finset.sum_apply,← map_smul,← map_sum,← he]
  rw [eq]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨U,hu,hU⟩ := h.1 (v i)
  refine ⟨⟨U.toSubmodule,hU,fun k ↦ U.toSubmodule.smul_mem _
    (U.apply_mem_toSubmodule k⁻¹ hu)⟩,fun g ↦ ?_⟩
  obtain ⟨a,ha⟩ := hf.2 (l i)
  obtain ⟨b,hb⟩ := h.2 (v i) g
  exact ⟨a * HopfAlgebra.antipode ℂ b,fun k ↦ by
    simp only [map_mul,ha,← point_inv,hb,map_smul,smul_eq_mul]⟩

end Langlands.HarishChandra.regularFunctions

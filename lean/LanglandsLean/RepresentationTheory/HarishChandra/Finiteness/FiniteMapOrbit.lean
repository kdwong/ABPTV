import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FinitePolynomialOrbit

/-! # Infinitesimal translates of an inclusion -/

noncomputable section

open Module Langlands.HarishChandra.Casimir

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V ι : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
  [AddCommGroup V] [Module ℂ V] [Fintype ι]

set_option backward.isDefEq.respectTransparency false in
/-- A finite space of maps valid simultaneously on the whole subspace.

Blueprint: harish_chandra.finite_map_orbit
-/
theorem finite_map_orbit (σ : g →ₗ⁅ℂ⁆ End ℂ V) (M : Submodule ℂ V)
    (X : ι → g) (hX : Submodule.span ℂ (Set.range X) = ⊤)
    (h : ∀ i, ∃ L : List ℝ, M ≤ LinearMap.ker (quadraticProduct (σ (X i)) L)) :
    ∃ U : Submodule ℂ (M →ₗ[ℂ] V), M.subtype ∈ U ∧ Module.Finite ℂ U ∧
      ∀ Y f, f ∈ U → (σ Y).comp f ∈ U := by
  let δ : g →ₗ⁅ℂ⁆ End ℂ (M →ₗ[ℂ] V) :=
    { toLinearMap := (LinearMap.llcomp ℂ M V V).comp σ.toLinearMap
      map_lie' := by
        intro Y Z
        ext f v
        change σ ⁅Y,Z⁆ (f v) = σ Y (σ Z (f v)) - σ Z (σ Y (f v))
        rw [σ.map_lie]
        rfl }
  let W := Submodule.span ℂ {M.subtype}
  have hh (i) : ∃ L : List ℝ, W ≤ LinearMap.ker (quadraticProduct (δ (X i)) L) := by
    obtain ⟨L,hL⟩ := h i
    refine ⟨L,Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)⟩
    apply LinearMap.mem_ker.mpr
    ext x
    have he (l : List ℝ) (f : M →ₗ[ℂ] V) :
        quadraticProduct (δ (X i)) l f x = quadraticProduct (σ (X i)) l (f x) := by
      induction l with
      | nil => rfl
      | cons r l ih =>
        rw [quadraticProduct_cons,quadraticProduct_cons,LinearMap.add_apply,LinearMap.smul_apply]
        exact congrArg (fun y ↦ σ (X i) (σ (X i) y) + (algebraMap ℝ ℂ r) • y) ih
    exact (he L M.subtype).trans (hL x.property)
  have : Module.Finite ℂ W := by unfold W; infer_instance
  obtain ⟨U,hU,hf,hs⟩ := finite_polynomial_orbit δ W X hX hh
  exact ⟨U,hU (Submodule.mem_span_singleton_self _),hf,fun Y _ h ↦ hs Y h⟩

end Langlands.HarishChandra.Osborne

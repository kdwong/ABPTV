import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.LieGeneration

/-! # Finite generation over the enveloping algebra on a quotient -/

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {u V W : Type*} [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {σ : u →ₗ⁅ℂ⁆ End ℂ V} {δ : u →ₗ⁅ℂ⁆ End ℂ W}

/-- The image of a generating set generates the quotient.

Blueprint: harish_chandra.quotient_lie_generation
-/
theorem lie_generation_of_surjection (hg : IsFinitelyGeneratedLieAction σ)
    (q : V →ₗ[ℂ] W) (hq : Function.Surjective q)
    (h : ∀ X v, q (σ X v) = δ X (q v)) : IsFinitelyGeneratedLieAction δ := by
  obtain ⟨S,hs,h₀⟩ := (lie_generation_iff σ).mp hg
  refine (lie_generation_iff δ).mpr ⟨q '' S,hs.image _,fun U hu he ↦ ?_⟩
  have ht : U.comap q = ⊤ := by
    refine h₀ _ (fun x hx ↦ hu ⟨x,hx,rfl⟩) fun X v hv ↦ ?_
    change q (σ X v) ∈ U
    rw [h]
    exact he X hv
  refine top_unique fun w _ ↦ ?_
  obtain ⟨v,rfl⟩ := hq w
  exact (show v ∈ U.comap q from ht.symm ▸ Submodule.mem_top)

end Langlands.HarishChandra

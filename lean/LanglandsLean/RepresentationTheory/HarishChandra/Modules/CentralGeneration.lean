import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralAction
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.LieGeneration

/-! # Finite generation along a surjection and a scalar twist -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g g₁ V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing g₁] [LieAlgebra ℂ g₁]
  [AddCommGroup V] [Module ℂ V] {r : g₁ →ₗ⁅ℂ⁆ g}

/-- The two actions have the same finite generating sets.

Blueprint: harish_chandra.central_generation
-/
theorem central_generation_iff (hr : Function.Surjective r)
    (c : LieCharacter ℂ g₁) (σ : g →ₗ⁅ℂ⁆ End ℂ V) :
    IsFinitelyGeneratedLieAction (centralAction r c σ) ↔ IsFinitelyGeneratedLieAction σ := by
  rw [lie_generation_iff,lie_generation_iff]
  constructor
  · rintro ⟨S,hs,hg⟩
    refine ⟨S,hs,fun U hu h ↦ hg U hu (fun X v hv ↦ ?_)⟩
    exact U.add_mem (h (r X) hv) (U.smul_mem (c X) hv)
  rintro ⟨S,hs,hg⟩
  refine ⟨S,hs,fun U hu h ↦ hg U hu (fun Y v hv ↦ ?_)⟩
  obtain ⟨X,rfl⟩ := hr Y
  have hx : σ (r X) v + c X • v ∈ U := h X hv
  exact (U.add_mem_iff_left (U.smul_mem (c X) hv)).mp hx

end Langlands.HarishChandra

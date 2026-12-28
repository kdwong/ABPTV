import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.LieGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairActions

/-! # Finite generation and change of realization -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {κ : Representation ℂ K W}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} {δ : g →ₗ⁅ℂ⁆ Module.End ℂ W}

/-- An isomorphism of simultaneous representations transports finite generation.

Blueprint: harish_chandra.finite_generation_equiv
-/
theorem finite_generation_equiv (α : Representation.Equiv (joint ρ σ) (joint κ δ))
    (hg : IsFinitelyGeneratedLieAction σ) : IsFinitelyGeneratedLieAction δ := by
  obtain ⟨S,hs,h⟩ := (lie_generation_iff σ).mp hg
  refine (lie_generation_iff δ).mpr ⟨α '' S,hs.image _,fun U hu he ↦ ?_⟩
  have ht : U.comap α.toLinearMap = ⊤ := by
    refine h _ (fun x hx ↦ hu ⟨x,hx,rfl⟩) fun X v hv ↦ ?_
    have hX : α (σ X v) = δ X (α v) :=
      α.toIntertwiningMap.isIntertwining _ _ (FreeMonoid.of (.inr X)) v
    change α (σ X v) ∈ U
    rw [hX]
    exact he X hv
  refine top_unique fun w _ ↦ ?_
  obtain ⟨v,rfl⟩ := α.surjective w
  exact (show v ∈ U.comap α.toLinearMap from ht.symm ▸ Submodule.mem_top)

end Langlands.HarishChandra

import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.SimpleModule.Isotypic

/-! # A nonzero isotypic representation contains its type -/

noncomputable section
namespace Langlands.RealCoveringGroups
open Representation
open scoped MonoidAlgebra

/-- A nonzero semisimple representation isotypic of a fixed type contains that
type via an actual injective intertwiner.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem exists_injective_intertwiner_of_isotypic
    {k H F V : Type*} [Field k] [Group H]
    [AddCommGroup F] [Module k F] [AddCommGroup V] [Module k V]
    (δ : Representation k H F) (ρ : Representation k H V) [Nontrivial V]
    [IsSemisimpleModule k[H] ρ.asModule]
    (h : IsIsotypicOfType k[H] ρ.asModule δ.asModule) :
    ∃ f : IntertwiningMap δ ρ, Function.Injective f := by
  have : Nontrivial ρ.asModule := ρ.asModuleEquiv.toEquiv.nontrivial
  obtain ⟨N, hN⟩ := IsSemisimpleModule.exists_simple_submodule k[H] ρ.asModule
  let := hN
  obtain ⟨e⟩ := h N
  let l : δ.asModule →ₗ[k[H]] ρ.asModule := N.subtype.comp e.symm.toLinearMap
  refine ⟨(IntertwiningMap.equivLinearMapAsModule δ ρ).symm l, ?_⟩
  exact N.subtype_injective.comp e.symm.injective

end Langlands.RealCoveringGroups
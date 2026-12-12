import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Semisimple

/-! # Exactness of multiplicity spaces for a semisimple group action -/

open scoped MonoidAlgebra

namespace Langlands.RealCoveringGroups

variable {k K U V W : Type*} [Field k] [Monoid K]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {μ : Representation k K U} {ρ : Representation k K V} {π : Representation k K W}

/-- A subrepresentation of a semisimple representation is semisimple. -/
theorem semisimpleCompactAction_of_injective (hρ : Representation.IsSemisimpleRepresentation ρ)
    (j : μ.IntertwiningMap ρ) (hj : Function.Injective j) : Representation.IsSemisimpleRepresentation μ := by
  letI : IsSemisimpleModule k[K] ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp hρ
  exact (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule μ).mpr
    (IsSemisimpleModule.of_injective (Representation.IntertwiningMap.equivLinearMapAsModule μ ρ j) hj)

/-- Every map into a quotient of a semisimple representation has an equivariant lift. -/
theorem exists_intertwining_lift_of_semisimple (hρ : Representation.IsSemisimpleRepresentation ρ)
    (q : ρ.IntertwiningMap π) (hq : Function.Surjective q) (f : μ.IntertwiningMap π) :
    ∃ a : μ.IntertwiningMap ρ, ∀ u, q (a u) = f u := by
  letI : IsSemisimpleModule k[K] ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp hρ
  let Q := Representation.IntertwiningMap.equivLinearMapAsModule ρ π q
  obtain ⟨a, ha⟩ := IsSemisimpleModule.lifting_property Q hq
    (Representation.IntertwiningMap.equivLinearMapAsModule μ π f)
  exact ⟨(Representation.IntertwiningMap.equivLinearMapAsModule μ ρ).symm a,
    fun u ↦ DFunLike.congr_fun ha (μ.asModuleEquiv.symm u)⟩

end Langlands.RealCoveringGroups

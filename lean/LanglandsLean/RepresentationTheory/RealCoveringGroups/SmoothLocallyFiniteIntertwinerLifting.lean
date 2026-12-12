import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCompactIntertwinerLifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSmoothSubrepresentation

/-!
# Exactness of compact-type multiplicity spaces

The compact action is semisimple. Exactness of intertwining spaces follows
by lifting along the corresponding surjection of group-algebra modules.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

/-- Every intertwiner from a finite-dimensional smooth representation
lifts across a surjective intertwiner with smooth locally finite domain.

Blueprint: unitary_shimura.smooth_locally_finite_intertwiner_lifting
-/
theorem exists_intertwining_lift_of_smoothLocallyFinite
    {E H K U V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ K U} {ρ : Representation ℂ K V} {σ : Representation ℂ K W}
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (q : ρ.IntertwiningMap σ) (hq : Function.Surjective q)
    (f : τ.IntertwiningMap σ) :
    ∃ a : τ.IntertwiningMap ρ, ∀ u, q (a u) = f u := by
  exact exists_intertwining_lift_of_semisimple (isSemisimpleRepresentation_of_smoothLocallyFinite ρ hρ) q hq f

end Langlands.RealCoveringGroups

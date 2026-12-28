import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SmoothLocallyFinite

/-! # Restriction of smooth locally finite representations -/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {E C E' C' K K' V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace C]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace C']
  {I : ModelWithCorners ℝ E C} {I' : ModelWithCorners ℝ E' C'}
  [Group K] [TopologicalSpace K] [ChartedSpace C K]
  [Group K'] [TopologicalSpace K'] [ChartedSpace C' K']
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  {ρ : Representation ℂ K V}

/-- Restriction along a smooth homomorphism preserves smoothness of a
finite-dimensional representation.

Blueprint: unitary_shimura.smooth_locally_finite
-/
theorem IsSmoothFiniteRepresentation.comp
    {hV : Module.Finite ℂ V} (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (f : K' →* K) (hf : ContMDiff I' I ∞ f) :
    IsSmoothFiniteRepresentation (I := I') hV (ρ.comp f) := by
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  apply (isSmoothFiniteRepresentation_iff_contMDiff hV (ρ.comp f) e).mpr
  intro v
  exact ((isSmoothFiniteRepresentation_iff_contMDiff hV ρ e).mp hρ v).comp hf

/-- Restriction along a smooth homomorphism preserves smooth local finiteness.

Blueprint: unitary_shimura.smooth_locally_finite
-/
theorem IsSmoothLocallyFinite.comp
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (f : K' →* K) (hf : ContMDiff I' I ∞ f) :
    IsSmoothLocallyFinite (I := I') (ρ.comp f) := by
  intro v
  obtain ⟨S, hv, hS, hSm⟩ := hρ v
  let T : Subrepresentation (ρ.comp f) :=
    ⟨S.toSubmodule, fun k w hw ↦ S.apply_mem_toSubmodule (f k) hw⟩
  have hs : IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation :=
    smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hSm
  exact ⟨T, hv, hS, smoothFiniteRepresentation_change_realScalars hS T.toRepresentation (hs.comp f hf)⟩

end Langlands.RealCoveringGroups

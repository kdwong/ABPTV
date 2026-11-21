import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicityExactness

/-! # Compact multiplicities in the two-block comparison -/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

/-- The middle image and the full composite have the same compact
multiplicity whenever the outer maps are respectively surjective and
injective on the given compact multiplicity spaces.

Blueprint: unitary_shimura.type_a_parabolic_coordinate_interchanges
-/
theorem typeACompactMultiplicity_range_composition
    {E H K U V₀ V₁ V₂ V₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V₀] [Module ℂ V₀] [Module ℝ V₀] [IsScalarTower ℝ ℂ V₀]
    [AddCommGroup V₁] [Module ℂ V₁] [Module ℝ V₁] [IsScalarTower ℝ ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃]
    {μ : Representation ℂ K U} {ρ₀ : Representation ℂ K V₀} {ρ₁ : Representation ℂ K V₁}
    {ρ₂ : Representation ℂ K V₂} {ρ₃ : Representation ℂ K V₃}
    (hμ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) μ)
    (h₀ : IsSmoothLocallyFinite (I := I) ρ₀) (h₁ : IsSmoothLocallyFinite (I := I) ρ₁)
    (A : ρ₀.IntertwiningMap ρ₁) (B : ρ₁.IntertwiningMap ρ₂) (C : ρ₂.IntertwiningMap ρ₃)
    (hA : Function.Surjective (fun f : μ.IntertwiningMap ρ₀ ↦ A.comp f))
    (hC : Function.Injective (fun f : μ.IntertwiningMap ρ₂ ↦ C.comp f)) :
    Nonempty ((μ.IntertwiningMap B.range.toRepresentation) ≃ₗ[ℂ]
      (μ.IntertwiningMap (C.comp (B.comp A)).range.toRepresentation)) := by
  let a := IntertwiningMap.llcomp μ ρ₀ ρ₁ A
  let b := IntertwiningMap.llcomp μ ρ₁ ρ₂ B
  let c := IntertwiningMap.llcomp μ ρ₂ ρ₃ C
  let t := IntertwiningMap.llcomp μ ρ₀ ρ₃ (C.comp (B.comp A))
  have hfac (f : μ.IntertwiningMap ρ₀) : t f = c (b (a f)) := DFunLike.ext _ _ fun _ ↦ rfl
  let J : b.range →ₗ[ℂ] t.range :=
    (c.comp b.range.subtype).codRestrict t.range fun x ↦ by
      obtain ⟨y, hy⟩ := x.property
      obtain ⟨f, hf⟩ := hA y
      have hf' : a f = y := hf
      exact ⟨f, (hfac f).trans (congrArg c ((congrArg b hf').trans hy))⟩
  have hJ : Function.Bijective J := by
    constructor
    · intro x y h
      exact Subtype.ext (hC (congrArg Subtype.val h))
    · intro y
      obtain ⟨f, hf⟩ := y.property
      exact ⟨⟨b (a f), ⟨a f, rfl⟩⟩, Subtype.ext ((hfac f).symm.trans hf)⟩
  obtain ⟨e⟩ := intertwiningMap_equiv_postcompRange_of_smoothLocallyFinite hμ h₁ B
  obtain ⟨f⟩ := intertwiningMap_equiv_postcompRange_of_smoothLocallyFinite hμ h₀ (C.comp (B.comp A))
  exact ⟨e.trans ((LinearEquiv.ofBijective J hJ).trans f.symm)⟩

end Langlands.RealCoveringGroups

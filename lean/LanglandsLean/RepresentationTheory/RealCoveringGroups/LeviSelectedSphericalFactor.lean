import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviRotationTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDistinguishedPrincipalSeries

/-! # The distinguished spherical series of a split Levi factor -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing


set_option backward.isDefEq.respectTransparency false in
/-- A split selected Cartan coefficient has a trivial compact extension
on its own coefficient space. This extension restricts literally to the
selected coefficient and is equivalent to the usual scalar spherical type.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_sphericalCompact_extension_on_selectedCartan
    {E H K M N V W J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [Group M] [Group N]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [Module.Finite ℂ V] [AddCommGroup W] [Module ℂ W]
    (i : M →* K) (L : M →* N) (δ : Representation ℂ N W) (hδ : ∀ x, (δ.comp L) x = 1)
    (τ : Representation ℂ M V) [Representation.IsIrreducible τ]
    (l : Representation.IntertwiningMap τ (δ.comp L)) (hli : Function.Injective l)
    (Z : J → GroupLieAlgebra I K) :
    let μ := Representation.trivial ℂ K V
    ∃ hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ,
      μ.comp i = τ ∧ Representation.IsIrreducible μ ∧
      Nonempty (Representation.Equiv (Representation.trivial ℂ K ℂ) μ) ∧
      HasRepresentationLevelAtMost inferInstance μ hμ Z 0 := by
  intro μ
  obtain ⟨e⟩ := nonempty_trivialCartanEquiv_of_splitLeviCartan_embedding L δ hδ τ l hli
  let eK : Representation.Equiv (Representation.trivial ℂ K ℂ) μ :=
    Representation.Equiv.mk e.toLinearEquiv (fun k ↦ by
      change e.toLinearEquiv.toLinearMap.comp (LinearMap.id : ℂ →ₗ[ℂ] ℂ) =
        (LinearMap.id : V →ₗ[ℂ] V).comp e.toLinearEquiv.toLinearMap
      rw [LinearMap.comp_id, LinearMap.id_comp])
  have hres : μ.comp i = τ := by
    apply MonoidHom.ext
    intro m
    apply LinearMap.ext
    intro x
    apply hli
    change l x = l (τ m x)
    rw [l.isIntertwining, hδ m, Module.End.one_apply]
  let : Representation.IsIrreducible (Representation.trivial ℂ K ℂ) :=
    trivialComplexRepresentation_irreducible
  have hμs : IsSmoothFiniteRepresentation (I := I) inferInstance μ :=
    isSmoothFiniteRepresentation_of_representationEquiv
      (trivialComplexRepresentation_smooth (I := I)) eK
  exact ⟨hμs, hres, irreducible_of_representationEquiv eK.symm, ⟨eK⟩,
    (hasRepresentationLevelAtMost_iff_of_equiv inferInstance inferInstance _ _
      (trivialComplexRepresentation_smooth (I := I)) hμs eK Z 0).mp
        (trivialComplexRepresentation_level_zero Z)⟩

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviRotationTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDistinguishedPrincipalSeries

/-! # The distinguished spherical series of a split Levi factor -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A Cartan type selected in a trivial split pullback is equivalent
to the scalar Cartan type of the normalized spherical principal series.
The compact type has level zero and specifies the distinguished
subquotient at the given parameter.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_distinguishedSphericalFactor_of_selectedLeviCartan
    {EG EB EK G A N V W J : Type*}
    [Group G] [TopologicalSpace G] [T2Space G] [Group N]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (B K M : Subgroup G) [Finite M] [CompactSpace K] (hM : M = B ⊓ K)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (L : M →* N) (δ : Representation ℂ N W) (hδ : ∀ x, (δ.comp L) x = 1)
    (τ : Representation ℂ M V) [Representation.IsIrreducible τ]
    (l : Representation.IntertwiningMap τ (δ.comp L)) (hli : Function.Injective l)
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (hret : ∀ x : M, m (Subgroup.inclusion (hM.le.trans inf_le_left) x) = x)
    (hlogM : logA.comp (Subgroup.inclusion (hM.le.trans inf_le_left)) = 1)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (Z : J → GroupLieAlgebra 𝓘(ℝ, EK) K)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let δ₀ := Representation.trivial ℂ M ℂ
    let μ₀ := Representation.trivial ℂ K ℂ
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ₀ roots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    Nonempty (Representation.Equiv δ₀ τ) ∧
      μ₀.comp (Subgroup.inclusion (hM.le.trans inf_le_right)) = δ₀ ∧
      Representation.IsIrreducible μ₀ ∧
      HasRepresentationLevelAtMost inferInstance μ₀
        (trivialComplexRepresentation_smooth (I := 𝓘(ℝ, EK))) Z 0 ∧
      HasDistinguishedJointTypeSubquotient μ₀ P.toRepresentation
        (normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA δ₀ roots ν) := by
  intro δ₀ μ₀ P instP
  let : Representation.IsIrreducible δ₀ := trivialComplexRepresentation_irreducible
  have hres : μ₀.comp (Subgroup.inclusion (hM.le.trans inf_le_right)) = δ₀ := by
    ext x
    rfl
  have hμ (v : ℂ) : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, ℂ) ∞ (fun x : K ↦ μ₀ x v) :=
    contMDiff_const
  obtain ⟨_, _, _, hJ⟩ := normalizedPrincipalSeries_properties_of_cartan_retraction
    B K M hM m logA hm hlog hret hlogM b k hBK hb hk δ₀ μ₀ hμ hres roots ν
  exact ⟨nonempty_trivialCartanEquiv_of_splitLeviCartan_embedding L δ hδ τ l hli,
    hres, trivialComplexRepresentation_irreducible,
    trivialComplexRepresentation_level_zero Z, hJ⟩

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

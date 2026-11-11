import LanglandsLean.RepresentationTheory.RealCoveringGroups.FullSphericalCoveringCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EqualSubgroupSphericalNormalization

/-!
# The two full original spherical families on one common cover

The two original full families are compared with their own actual
covering-Cartan families and then their original coordinate realizations.
Equality of the original inverse-image subgroups and the actual global
logarithm identity compare these realizations by normalization.

`Multiplicative V` denotes the additive original Cartan coordinates.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped Classical ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup
attribute [local instance 100] LieRing.ofAssociativeRing

local instance commonCoverFullSphericalRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7000000 in
/-- The literal complementary-series sets of the two full original
groups agree under the exact dual coordinate map, by their actual
common-cover logarithms and original positive-root sets.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem full_sphericalComplementarySeries_eq_of_common_cover_logarithms
    {EG₁ EG₂ EK₁ EK₂ EE E G₁ G₂ V₁ V₂ : Type*}
    [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] [CompleteSpace EG₁]
    [FiniteDimensional ℝ EG₁]
    [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [CompleteSpace EG₂]
    [FiniteDimensional ℝ EG₂]
    [NormedAddCommGroup EK₁] [NormedSpace ℝ EK₁] [FiniteDimensional ℝ EK₁]
    [NormedAddCommGroup EK₂] [NormedSpace ℝ EK₂] [FiniteDimensional ℝ EK₂]
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE]
    [FiniteDimensional ℝ EE]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [T2Space G₁]
    [ChartedSpace EG₁ G₁] [LieGroup 𝓘(ℝ, EG₁) ∞ G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [T2Space G₂]
    [ChartedSpace EG₂ G₂] [LieGroup 𝓘(ℝ, EG₂) ∞ G₂]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [ChartedSpace EE E] [LieGroup 𝓘(ℝ, EE) ∞ E]
    (B₁ K₁ M₁ : Subgroup G₁) (B₂ K₂ M₂ : Subgroup G₂)
    [CompactSpace K₁] [CompactSpace K₂]
    [ChartedSpace EK₁ K₁] [LieGroup 𝓘(ℝ, EK₁) ∞ K₁]
    [ChartedSpace EK₂ K₂] [LieGroup 𝓘(ℝ, EK₂) ∞ K₂]
    (hMB₁ : M₁ ≤ B₁) (hMB₂ : M₂ ≤ B₂)
    (m₁ : B₁ →* M₁) (m₂ : B₂ →* M₂)
    (hm₁ : Continuous m₁) (hm₂ : Continuous m₂)
    (hret₁ : ∀ x : M₁, m₁ (Subgroup.inclusion hMB₁ x) = x)
    (hret₂ : ∀ x : M₂, m₂ (Subgroup.inclusion hMB₂ x) = x)
    (hmcomp₁ : ∀ b : B₁, (b : G₁) ∈ Subgroup.connectedComponentOfOne G₁ →
      (m₁ b : G₁) ∈ Subgroup.connectedComponentOfOne G₁)
    (hmcomp₂ : ∀ b : B₂, (b : G₂) ∈ Subgroup.connectedComponentOfOne G₂ →
      (m₂ b : G₂) ∈ Subgroup.connectedComponentOfOne G₂)
    [SimplyConnectedSpace m₁.ker] [LocallyPathConnectedSpace m₁.ker]
    [SimplyConnectedSpace m₂.ker] [LocallyPathConnectedSpace m₂.ker]
    (log₁ : B₁ →* Multiplicative V₁) (log₂ : B₂ →* Multiplicative V₂)
    (a₁ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG₁) G₁))
    (a₂ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG₂) G₂))
    (c₁ : a₁ ≃ₗ[ℝ] V₁) (c₂ : a₂ ≃ₗ[ℝ] V₂)
    (positive₁ : Multiplicative V₁ →* G₁) (positive₂ : Multiplicative V₂ →* G₂)
    (hpositive₁ : Function.Injective positive₁) (hpositive₂ : Function.Injective positive₂)
    (hexp₁ : ∀ X : V₁, positive₁ (Multiplicative.ofAdd X) =
      lieGroupExp (I := 𝓘(ℝ, EG₁)) (c₁.symm X : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁))
    (hexp₂ : ∀ X : V₂, positive₂ (Multiplicative.ofAdd X) =
      lieGroupExp (I := 𝓘(ℝ, EG₂)) (c₂.symm X : GroupLieAlgebra 𝓘(ℝ, EG₂) G₂))
    (roots₁ : Finset (V₁ →ₗ[ℝ] ℝ)) (roots₂ : Finset (V₂ →ₗ[ℝ] ℝ))
    (hrestriction₁ : ∀ ν : V₁ →ₗ[ℝ] ℂ,
      HasSphericalDistinguishedPrincipalSeriesRestriction (EG := EG₁) (EK := EK₁)
        B₁ K₁ M₁ m₁ log₁ (Representation.trivial ℂ M₁ ℂ)
          (Representation.trivial ℂ K₁ ℂ) roots₁ ν)
    (hrestriction₂ : ∀ ν : V₂ →ₗ[ℝ] ℂ,
      HasSphericalDistinguishedPrincipalSeriesRestriction (EG := EG₂) (EK := EK₂)
        B₂ K₂ M₂ m₂ log₂ (Representation.trivial ℂ M₂ ℂ)
          (Representation.trivial ℂ K₂ ℂ) roots₂ ν)
    (F : V₂ ≃ₗ[ℝ] V₁)
    (hroots : roots₂ = roots₁.image (fun α ↦ α.comp F.toLinearMap)) :
    let S₁ := Subgroup.connectedComponentOfOne G₁
    let S₂ := Subgroup.connectedComponentOfOne G₂
    let : LocallyConnectedSpace G₁ := ChartedSpace.locallyConnectedSpace EG₁ G₁
    let : LocallyConnectedSpace G₂ := ChartedSpace.locallyConnectedSpace EG₂ G₂
    let : Fact (IsOpen (S₁ : Set G₁)) := ⟨isOpen_connectedComponent⟩
    let : Fact (IsOpen (S₂ : Set G₂)) := ⟨isOpen_connectedComponent⟩
    ∀ (q₁ : E →* S₁) (q₂ : E →* S₂),
      IsCoveringMap (q₁ : E → S₁) → IsCoveringMap (q₂ : E → S₂) →
      Function.Surjective q₁ → Function.Surjective q₂ →
      IsLocalDiffeomorph 𝓘(ℝ, EE) 𝓘(ℝ, EG₁) ∞ q₁ →
      IsLocalDiffeomorph 𝓘(ℝ, EE) 𝓘(ℝ, EG₂) ∞ q₂ →
      let P₁ := S₁.subtype.comp q₁
      let P₂ := S₂.subtype.comp q₂
      ∀ (hB : B₁.comap P₁ = B₂.comap P₂),
        K₁.comap P₁ = K₂.comap P₂ →
        (∀ b : B₁.comap P₁,
          F (log₂ (P₂.subgroupComap B₂ ((MulEquiv.subgroupCongr hB) b))).toAdd =
            (log₁ (P₁.subgroupComap B₁ b)).toAdd) →
        let P := fun ν : V₁ →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries 𝓘(ℝ, EG₁)
          B₁ K₁ m₁ log₁ (Representation.trivial ℂ M₁ ℂ) roots₁ ν
        let Q := fun ν : V₂ →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries 𝓘(ℝ, EG₂)
          B₂ K₂ m₂ log₂ (Representation.trivial ℂ M₂ ℂ) roots₂ ν
        let : ∀ ν, AddCommGroup (P ν).toSubmodule :=
          fun ν ↦ Submodule.addCommGroup (R := ℂ) (P ν).toSubmodule
        let : ∀ ν, AddCommGroup (Q ν).toSubmodule :=
          fun ν ↦ Submodule.addCommGroup (R := ℂ) (Q ν).toSubmodule
        distinguishedComplementarySeries (Representation.trivial ℂ K₁ ℂ)
            (fun ν ↦ (P ν).toRepresentation)
            (fun ν ↦ normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG₁)
              B₁ K₁ m₁ log₁ (Representation.trivial ℂ M₁ ℂ) roots₁ ν) =
          (fun ν : V₁ →ₗ[ℝ] ℂ ↦ ν.comp F.toLinearMap) ⁻¹'
            distinguishedComplementarySeries (Representation.trivial ℂ K₂ ℂ)
              (fun ν ↦ (Q ν).toRepresentation)
              (fun ν ↦ normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG₂)
                B₂ K₂ m₂ log₂ (Representation.trivial ℂ M₂ ℂ) roots₂ ν) := by
  dsimp only
  let S₁ := Subgroup.connectedComponentOfOne G₁
  let S₂ := Subgroup.connectedComponentOfOne G₂
  let : LocallyConnectedSpace G₁ := ChartedSpace.locallyConnectedSpace EG₁ G₁
  let : LocallyConnectedSpace G₂ := ChartedSpace.locallyConnectedSpace EG₂ G₂
  let : Fact (IsOpen (S₁ : Set G₁)) := ⟨isOpen_connectedComponent⟩
  let : Fact (IsOpen (S₂ : Set G₂)) := ⟨isOpen_connectedComponent⟩
  intro q₁ q₂ hq₁ hq₂ hqs₁ hqs₂ hd₁ hd₂ hB hK hlog
  obtain ⟨m₀₁, c₀₁, mh₁, A₁, lh₁, hmh₁, hfix₁, hcomm₁,
      hA₁, hl₁, hDh₁, hDc₁, hCS₁⟩ :=
    exists_full_spherical_covering_family_in_original_coordinates 𝓘(ℝ, EE)
      B₁ K₁ M₁ hMB₁ m₁ hm₁ hret₁ hmcomp₁ log₁ a₁ c₁
        positive₁ hpositive₁ hexp₁ roots₁ hrestriction₁ q₁ hq₁ hqs₁ hd₁
  obtain ⟨m₀₂, c₀₂, mh₂, A₂, lh₂, hmh₂, hfix₂, hcomm₂,
      hA₂, hl₂, hDh₂, hDc₂, hCS₂⟩ :=
    exists_full_spherical_covering_family_in_original_coordinates 𝓘(ℝ, EE)
      B₂ K₂ M₂ hMB₂ m₂ hm₂ hret₂ hmcomp₂ log₂ a₂ c₂
        positive₂ hpositive₂ hexp₂ roots₂ hrestriction₂ q₂ hq₂ hqs₂ hd₂
  let B₀₁ := B₁.comap S₁.subtype
  let B₀₂ := B₂.comap S₂.subtype
  let K₀₁ := K₁.comap S₁.subtype
  let K₀₂ := K₂.comap S₂.subtype
  let qb₁ := (S₁.subtype.subgroupComap B₁).comp (q₁.subgroupComap B₀₁)
  let qb₂ := (S₂.subtype.subgroupComap B₂).comp (q₂.subgroupComap B₀₂)
  have hB' : B₀₁.comap q₁ = B₀₂.comap q₂ := hB
  have hK' : K₀₁.comap q₁ = K₀₂.comap q₂ := hK
  have hlog' (b : B₀₁.comap q₁) :
      F ((log₂.comp qb₂) ((MulEquiv.subgroupCongr hB') b)).toAdd =
        ((log₁.comp qb₁) b).toAdd := hlog b
  obtain ⟨_, hCScommon⟩ :=
    sphericalComplementarySeries_eq_of_equal_subgroups_and_logarithms 𝓘(ℝ, EE)
      (B₀₁.comap q₁) (B₀₂.comap q₂) (K₀₁.comap q₁) (K₀₂.comap q₂)
      hB' hK' mh₁ mh₂ (log₁.comp qb₁) (log₂.comp qb₂) F hlog'
      roots₁ roots₂ hroots hDc₁
  rw [hCS₁, hCS₂]
  exact hCScommon

end Langlands.RealCoveringGroups

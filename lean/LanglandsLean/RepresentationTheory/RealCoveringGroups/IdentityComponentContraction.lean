import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCoverContractionComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieEquivalence

/-!
# Restriction of the original contraction criterion

Proper smooth homomorphisms preserve and reflect the original
contraction criterion. The actual identity-component inclusion is
proper because its image is closed, and has its original open charts.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold NNReal

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

local instance identityComponentContractionRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original contraction criterion restricts along a proper smooth
homomorphism, using its actual differential and original subgroup comap.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem subgroup_contraction_criterion_comap_of_isProperMap
    {ES EG S G : Type*}
    [NormedAddCommGroup ES] [NormedSpace ℝ ES] [CompleteSpace ES]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [Group S] [TopologicalSpace S] [T2Space S]
    [ChartedSpace ES S] [LieGroup 𝓘(ℝ, ES) ∞ S]
    [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    (p : S →* G) (hproper : IsProperMap (p : S → G))
    (hsm : ContMDiff 𝓘(ℝ, ES) 𝓘(ℝ, EG) ∞ p)
    (H : GroupLieAlgebra 𝓘(ℝ, ES) S) (B : Subgroup G)
    (hB : ∀ g : G, g ∈ B ↔ IsCompact (closure (Set.range (fun t : ℝ≥0 ↦
      lieGroupExp (I := 𝓘(ℝ, EG)) (-((t : ℝ) • LieGroups.homLieDifferential
        (I := 𝓘(ℝ, ES)) (J := 𝓘(ℝ, EG)) p H)) * g *
      lieGroupExp (I := 𝓘(ℝ, EG)) ((t : ℝ) • LieGroups.homLieDifferential
        (I := 𝓘(ℝ, ES)) (J := 𝓘(ℝ, EG)) p H))))) :
    ∀ x : S, x ∈ B.comap p ↔ IsCompact (closure (Set.range (fun t : ℝ≥0 ↦
      lieGroupExp (I := 𝓘(ℝ, ES)) (-((t : ℝ) • H)) * x *
        lieGroupExp (I := 𝓘(ℝ, ES)) ((t : ℝ) • H)))) := by
  intro x
  change p x ∈ B ↔ _
  rw [hB]
  have h := isCompact_closure_range_comp_iff_of_isProperMap p hproper
    (fun t : ℝ≥0 ↦ lieGroupExp (I := 𝓘(ℝ, ES)) (-((t : ℝ) • H)) * x *
      lieGroupExp (I := 𝓘(ℝ, ES)) ((t : ℝ) • H))
  have hd : @Eq EG (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, ES)) (J := 𝓘(ℝ, EG)) p H)
      (mfderiv 𝓘(ℝ, ES) 𝓘(ℝ, EG) p (1 : S) H) := by
    rfl
  simpa only [map_mul, lieGroupExp_naturality p hsm, map_neg, map_smul, hd] using h

set_option backward.isDefEq.respectTransparency false in
/-- The actual closed identity-component inclusion restricts the
original subgroup contraction criterion. All exponentials and Lie
algebras use its original open-subgroup Lie structure.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem identityComponent_contraction_criterion
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    let S := Subgroup.connectedComponentOfOne G
    let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
    let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
    ∀ (H : GroupLieAlgebra 𝓘(ℝ, E) S) (B : Subgroup G),
      (∀ g : G, g ∈ B ↔ IsCompact (closure (Set.range (fun t : ℝ≥0 ↦
        lieGroupExp (I := 𝓘(ℝ, E)) (-((t : ℝ) • LieGroups.homLieDifferential
          (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) S.subtype H)) * g *
        lieGroupExp (I := 𝓘(ℝ, E)) ((t : ℝ) • LieGroups.homLieDifferential
          (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) S.subtype H))))) →
      ∀ x : S, x ∈ B.comap S.subtype ↔
        IsCompact (closure (Set.range (fun t : ℝ≥0 ↦
          lieGroupExp (I := 𝓘(ℝ, E)) (-((t : ℝ) • H)) * x *
            lieGroupExp (I := 𝓘(ℝ, E)) ((t : ℝ) • H)))) := by
  dsimp only
  let S := Subgroup.connectedComponentOfOne G
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
  let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
  let O : TopologicalSpace.Opens G := ⟨(S : Set G), isOpen_connectedComponent⟩
  have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (S.subtype : S → G) :=
    contMDiff_subtype_val (U := O)
  have hproper : IsProperMap (S.subtype : S → G) :=
    isClosed_connectedComponent.isProperMap_subtypeVal
  intro H B hB
  exact subgroup_contraction_criterion_comap_of_isProperMap S.subtype hproper hsm H B hB

end Langlands.RealCoveringGroups

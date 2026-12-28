import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCoverContractionComparison
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.OpenSubgroupLieEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieEquivalence

/-!
# The original finite cover as an ambient covering map

The original identity component is clopen. Composing an original cover
with that inclusion gives an ambient covering with empty fibers outside
the original identity component. Its actual local differential remains
invertible, its kernel remains the same finite subgroup, and it is proper.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology

namespace Langlands.RealCoveringGroups

/-!
## Common contraction curves in the original ambient groups

The actual identity-component inclusion is proper. Composing it with
the original finite covering gives a proper original ambient map, so
the full original subgroup inverse images can be compared directly.
-/

section

open scoped ContDiff Manifold NNReal

/-- The original finite covering followed by the actual identity-
component inclusion is a proper map into the original ambient group.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem finiteCovering_identityComponent_isProperMap
    {E G : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : E →* Subgroup.connectedComponentOfOne G)
    (hp : IsCoveringMap (p : E → Subgroup.connectedComponentOfOne G))
    (hsurj : Function.Surjective p) [Finite p.ker] :
    IsProperMap (((Subgroup.connectedComponentOfOne G).subtype.comp p) : E → G) :=
  isClosed_connectedComponent.isProperMap_subtypeVal.comp
    (isProperMap_of_covering_finite_ker p hsurj hp)

set_option backward.isDefEq.respectTransparency false in
/-- The same actual common tangent vector identifies the full original
subgroup inverse images under the original proper smooth maps.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem subgroupPreimages_eq_of_proper_contraction_criteria
    {EE EG₁ EG₂ E G₁ G₂ : Type*}
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE]
    [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] [CompleteSpace EG₁]
    [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [CompleteSpace EG₂]
    [Group E] [TopologicalSpace E] [T2Space E]
    [ChartedSpace EE E] [LieGroup 𝓘(ℝ, EE) ∞ E]
    [Group G₁] [TopologicalSpace G₁] [T2Space G₁]
    [ChartedSpace EG₁ G₁] [LieGroup 𝓘(ℝ, EG₁) ∞ G₁]
    [Group G₂] [TopologicalSpace G₂] [T2Space G₂]
    [ChartedSpace EG₂ G₂] [LieGroup 𝓘(ℝ, EG₂) ∞ G₂]
    (p₁ : E →* G₁) (p₂ : E →* G₂)
    (hproper₁ : IsProperMap (p₁ : E → G₁))
    (hproper₂ : IsProperMap (p₂ : E → G₂))
    (hsm₁ : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EG₁) ∞ p₁)
    (hsm₂ : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EG₂) ∞ p₂)
    (H : GroupLieAlgebra 𝓘(ℝ, EE) E) (B₁ : Subgroup G₁) (B₂ : Subgroup G₂)
    (hB₁ : ∀ g : G₁, g ∈ B₁ ↔ IsCompact (closure (Set.range (fun t : ℝ≥0 ↦
      lieGroupExp (I := 𝓘(ℝ, EG₁)) (-((t : ℝ) • LieGroups.homLieDifferential
        (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) p₁ H)) * g *
      lieGroupExp (I := 𝓘(ℝ, EG₁)) ((t : ℝ) • LieGroups.homLieDifferential
        (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) p₁ H)))))
    (hB₂ : ∀ g : G₂, g ∈ B₂ ↔ IsCompact (closure (Set.range (fun t : ℝ≥0 ↦
      lieGroupExp (I := 𝓘(ℝ, EG₂)) (-((t : ℝ) • LieGroups.homLieDifferential
        (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₂)) p₂ H)) * g *
      lieGroupExp (I := 𝓘(ℝ, EG₂)) ((t : ℝ) • LieGroups.homLieDifferential
        (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₂)) p₂ H))))) :
    B₁.comap p₁ = B₂.comap p₂ := by
  ext x
  change p₁ x ∈ B₁ ↔ p₂ x ∈ B₂
  rw [hB₁, hB₂]
  let γ (t : ℝ≥0) : E :=
    lieGroupExp (I := 𝓘(ℝ, EE)) (-((t : ℝ) • H)) * x *
      lieGroupExp (I := 𝓘(ℝ, EE)) ((t : ℝ) • H)
  have h₁ := isCompact_closure_range_comp_iff_of_isProperMap p₁ hproper₁ γ
  have h₂ := isCompact_closure_range_comp_iff_of_isProperMap p₂ hproper₂ γ
  have hd₁ : @Eq EG₁ (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) p₁ H)
      (mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EG₁) p₁ (1 : E) H) := by
    rfl
  have hd₂ : @Eq EG₂ (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₂)) p₂ H)
      (mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EG₂) p₂ (1 : E) H) := by
    rfl
  simpa only [γ, map_mul, lieGroupExp_naturality p₁ hsm₁,
    lieGroupExp_naturality p₂ hsm₂, map_neg, map_smul, hd₁, hd₂] using h₁.trans h₂.symm

end

open scoped ContDiff Manifold

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

/-- An original covering of a clopen subset remains an ambient
covering, with empty fibers on its open complement.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isCoveringMap_subtype_comp_of_isClopen
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (S : Set X) (hS : IsClopen S) (p : E → S) (hp : IsCoveringMap p) :
    IsCoveringMap (fun x : E ↦ (p x : X)) := by
  intro x
  by_cases hx : x ∈ S
  · exact ((hp ⟨x, hx⟩).subtypeVal_comp S hS.isOpen).to_isEvenlyCovered_preimage
  · have hempty : (fun y : E ↦ (p y : X)) ⁻¹' Sᶜ = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      exact hy (p y).property
    exact (IsEvenlyCovered.of_preimage_eq_empty Empty
      (hS.isClosed.isOpen_compl.mem_nhds hx) hempty).to_isEvenlyCovered_preimage

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The actual finite cover followed by the actual identity-component
inclusion has all original ambient covering, differential and properness
properties needed for the original full compact and Borel subgroups.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem identityComponent_covering_ambient_properties
    {EE EG E G : Type*}
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE]
    [FiniteDimensional ℝ EE]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [ChartedSpace EE E] [LieGroup 𝓘(ℝ, EE) ∞ E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G] :
    let S := Subgroup.connectedComponentOfOne G
    let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace EG G
    let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
    ∀ (p : E →* S), IsCoveringMap (p : E → S) → Function.Surjective p →
      IsLocalDiffeomorph 𝓘(ℝ, EE) 𝓘(ℝ, EG) ∞ p → Finite p.ker →
      let P := S.subtype.comp p
      IsCoveringMap (P : E → G) ∧
        IsLocalDiffeomorph 𝓘(ℝ, EE) 𝓘(ℝ, EG) ∞ P ∧
        IsProperMap (P : E → G) ∧ P.ker = p.ker ∧
        Finite P.ker ∧ P.range = S ∧
        Function.Bijective (LieGroups.homLieDifferential
          (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG)) P) ∧
        LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG)) P =
          (LieGroups.homLieDifferential (I := 𝓘(ℝ, EG)) (J := 𝓘(ℝ, EG)) S.subtype).comp
            (LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG)) p) := by
  dsimp only
  let S := Subgroup.connectedComponentOfOne G
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace EG G
  let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
  let O : TopologicalSpace.Opens G := ⟨(S : Set G), isOpen_connectedComponent⟩
  intro p hp hsurj hd hfinite
  let : Finite p.ker := hfinite
  let P := S.subtype.comp p
  have hi : IsLocalDiffeomorph 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ (S.subtype : S → G) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := O)
  have hP : IsLocalDiffeomorph 𝓘(ℝ, EE) 𝓘(ℝ, EG) ∞ P :=
    fun x ↦ IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, EG)) (P := G)
      (hf := hd x) (hg := hi (p x))
  have hker : P.ker = p.ker := by
    ext x
    change (p x : G) = 1 ↔ p x = 1
    constructor
    · intro h
      exact Subtype.ext h
    · intro h
      exact congrArg Subtype.val h
  have hPf : Finite P.ker := hker.symm ▸ hfinite
  have hrange : P.range = S := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (p y).property
    · intro hx
      obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  refine ⟨isCoveringMap_subtype_comp_of_isClopen (S : Set G)
      ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩ p hp,
    hP, finiteCovering_identityComponent_isProperMap p hp hsurj,
    hker, hPf, hrange, ?_, ?_⟩
  · exact (hP.mfderivToContinuousLinearEquiv (by simp) 1).bijective
  · exact LieGroups.homLieDifferential_comp p S.subtype hd.contMDiff hi.contMDiff

end Langlands.RealCoveringGroups

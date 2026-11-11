import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProperCommonContraction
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
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

local instance originalAmbientCoveringRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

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

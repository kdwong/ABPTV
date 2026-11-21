import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieStructure

/-! # Prescribed rotations on the compact identity component -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

variable {E H G V K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Group K] [TopologicalSpace K] [ChartedSpace V K] [LieGroup 𝓘(ℝ, V) ∞ K]

local instance normalizedRotationIdentityAmbientRegularity : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
/-- A prescribed normalized rotation restricts to the compact identity
component with the same projected curve and normalization.

Blueprint: unitary_shimura.normalized_root_rotations
-/
theorem IsNormalizedRootRotation.exists_identityComponent
    {i : K →* G} {φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G}
    {γ : ℝ → K} (hγ : IsNormalizedRootRotation (IG := I) (IK := 𝓘(ℝ, V)) i φ γ) :
    let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, V) ∞
    let : LocallyConnectedSpace K := ChartedSpace.locallyConnectedSpace V K
    let K₀ := Subgroup.connectedComponentOfOne K
    let : Fact (IsOpen (K₀ : Set K)) := ⟨isOpen_connectedComponent⟩
    ∃ γ₀ : ℝ → K₀,
      (∀ t, (γ₀ t).val = γ t) ∧
      IsNormalizedRootRotation (IG := I) (IK := 𝓘(ℝ, V)) (i.comp K₀.subtype) φ γ₀ := by
  intro _ _ K₀ _
  have hmem (t : ℝ) : γ t ∈ K₀ := by
    change γ t ∈ connectedComponent (1 : K)
    have ht : t ∈ connectedComponent (0 : ℝ) := by simp [PreconnectedSpace.connectedComponent_eq_univ]
    simpa only [hγ.2.1] using hγ.1.continuous.mapsTo_connectedComponent (0 : ℝ) ht
  let γ₀ (t : ℝ) : K₀ := ⟨γ t, hmem t⟩
  let U : TopologicalSpace.Opens K := ⟨(K₀ : Set K), isOpen_connectedComponent⟩
  have h₀ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ γ₀ :=
    (ContMDiff.subtypeVal_comp_iff U _).mp hγ.1
  exact ⟨γ₀, fun _ ↦ rfl, h₀, Subtype.ext hγ.2.1,
    fun s t ↦ Subtype.ext (hγ.2.2.1 s t), hγ.2.2.2⟩

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootRotations

/-!
# Original projection and rotations on the covered compact identity component

Home node: unitary_shimura.original_cover_identity_root_data.
The original covering projection is restricted along the actual open inclusion.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open LieAlgebra
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

local instance originalCoverIdentityRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {EG HG G E EK HK : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]
  (θ : MulAut G) (C : RealCoveringGroup.AlgebraicDoubleCover G E)
  [ChartedSpace HK (C.preimage (cartanFixedSubgroup θ))]
  [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]
  [LocallyConnectedSpace (C.preimage (cartanFixedSubgroup θ))]

local notation "Kt" => C.preimage (cartanFixedSubgroup θ)

/-- The actual original projection from the covered compact identity component
is smooth with finite kernel and the full original fixed differential range.

Blueprint: unitary_shimura.original_cover_identity_root_data
-/
theorem original_cover_identity_projection
    (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
    (hC : IsCoveringMap (C.proj : E → G))
    (hp : ContMDiff IK IG ∞ (C.proj.comp (Kt).subtype)) :
    let S := Subgroup.connectedComponentOfOne Kt
    let : Fact (IsOpen (S : Set Kt)) := ⟨isOpen_connectedComponent⟩
    let p := (C.proj.comp (Kt).subtype).comp S.subtype
    ContMDiff IK IG ∞ p ∧ Finite p.ker ∧
      LinearMap.range (LieGroups.homLieHom p
        (hp.comp (contMDiff_subtype_val (U := ⟨(S : Set Kt), isOpen_connectedComponent⟩)))).toLinearMap =
        (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule := by
  intro S _ p
  let O : TopologicalSpace.Opens Kt := ⟨(S : Set Kt), isOpen_connectedComponent⟩
  have hiS : ContMDiff IK IK ∞ (S.subtype : S → Kt) := contMDiff_subtype_val (U := O)
  let pK := C.proj.comp (Kt).subtype
  have hps : ContMDiff IK IG ∞ p := hp.comp hiS
  let : Finite pK.ker := preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  have hker : Finite p.ker := by
    let f : p.ker → pK.ker := fun X ↦ ⟨(X.1 : Kt), X.2⟩
    apply Finite.of_injective f
    intro X Y h
    have he : (X.1 : Kt) = (Y.1 : Kt) :=
      congrArg (fun Z : pK.ker ↦ Z.1) h
    exact Subtype.ext (Subtype.ext he)
  refine ⟨hps, hker, ?_⟩
  have hr := range_mfderiv_preimage_cartanFixedSubgroup θ C hs hi hC hp
  have hb := bijective_homLieDifferential_openSubgroup IK S
  have hcomp := LieGroups.homLieHom_comp S.subtype pK hiS hp
  apply le_antisymm
  · rintro Y ⟨X, rfl⟩
    have hY : (LieGroups.homLieHom p hps) X ∈
        LinearMap.range (LieGroups.homLieHom pK hp).toLinearMap := by
      rw [hcomp]
      exact ⟨(LieGroups.homLieHom S.subtype hiS) X, rfl⟩
    exact hr ▸ hY
  · intro Y hY
    have hYr : Y ∈ LinearMap.range (LieGroups.homLieHom pK hp).toLinearMap := hr.symm ▸ hY
    obtain ⟨X, hX⟩ := hYr
    obtain ⟨Z, hZ⟩ := hb.2 X
    refine ⟨Z, ?_⟩
    rw [hcomp]
    change (LieGroups.homLieHom pK hp)
      (LieGroups.homLieDifferential (I := IK) (J := IK) S.subtype Z) = Y
    rw [hZ]
    exact hX

/-- The same normalized rotation, restricted to the actual identity component,
retains its original normalization and every period.

Blueprint: unitary_shimura.original_cover_identity_root_data
-/
theorem normalized_root_rotation_on_original_identity_component
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (γ : ℝ → Kt) (hγ : IsNormalizedRootRotation (IG := IG) (IK := IK)
      (C.proj.comp (Kt).subtype) φ γ) :
    let S := Subgroup.connectedComponentOfOne Kt
    let : Fact (IsOpen (S : Set Kt)) := ⟨isOpen_connectedComponent⟩
    ∀ (δ : ℝ → S) (hδ : ∀ t, (δ t : Kt) = γ t),
      ContMDiff 𝓘(ℝ, ℝ) IK ∞ δ →
      IsNormalizedRootRotation (IG := IG) (IK := IK)
        ((C.proj.comp (Kt).subtype).comp S.subtype) φ δ ∧
      ∀ T : ℝ, γ T = 1 → δ T = 1 := by
  intro S _ δ hδ hδs
  have hδ₀ : δ 0 = 1 := Subtype.ext ((hδ 0).trans hγ.2.1)
  have hδmul (s t : ℝ) : δ (s + t) = δ s * δ t := by
    apply Subtype.ext
    simpa only [hδ, Subgroup.coe_mul] using hγ.2.2.1 s t
  refine ⟨⟨hδs, hδ₀, hδmul, ?_⟩, ?_⟩
  · have he : (fun t ↦ ((C.proj.comp (Kt).subtype).comp S.subtype) (δ t)) =
        (fun t ↦ (C.proj.comp (Kt).subtype) (γ t)) := by
      funext t
      change C.proj ((δ t : Kt) : E) = C.proj (γ t : E)
      rw [hδ t]
    rw [he]
    exact hγ.2.2.2
  · intro T hT
    exact Subtype.ext ((hδ T).trans hT)

end Langlands.RealCoveringGroups

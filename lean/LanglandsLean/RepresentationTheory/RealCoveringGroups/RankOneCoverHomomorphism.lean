import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverConstruction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieGroup

/-!
# Lifting actual rank-one homomorphisms through double covers

The home node is `unitary_shimura.rank_one_cover_factorization`, in
`RepresentationTheory.RealCoveringGroups`. ABPTV's rank-one integration
discussion following (4.3), p. 710, uses a lifted rank-one homomorphism.

Given the actual continuous homomorphism from Ma's real special linear
group, this theorem constructs its unique lift from the connected double
cover constructed in `RankOneCoverConstruction`. It first lifts through
the simply connected universal covering group, proves the homomorphism
law by covering uniqueness, and uses the target two-element kernel to
descend through the four-pi rotation subgroup.

No target lift or desired source period is assumed. The theorem does not
construct the initial linear rank-one homomorphism from a Lie algebra
homomorphism, and it does not assert smoothness without further hypotheses.
The private intermediate lifts are deliberately unmarked.
-/

noncomputable section
namespace Langlands.RealCoveringGroups

open Topology

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (C : RealCoveringGroup.AlgebraicDoubleCover G E)
  (hC : IsCoveringMap (C.proj : E → G))
  (f : RealCoveringGroup.RealSL 2 →* G) (hf : Continuous f)

private def universalTargetLift : C(Sl2UniversalCover,E) :=
  (hC.existsUnique_continuousMap_lifts
    ⟨f ∘ sl2UniversalCoverProjection,hf.comp sl2UniversalProjection_isCoveringMap.continuous⟩
    1 1 (by simp only [ContinuousMap.coe_mk,Function.comp_apply,map_one])).choose

omit [IsTopologicalGroup E] in
private theorem universalTargetLift_one : universalTargetLift C hC f hf 1 = 1 :=
  (hC.existsUnique_continuousMap_lifts
    ⟨f ∘ sl2UniversalCoverProjection,hf.comp sl2UniversalProjection_isCoveringMap.continuous⟩
    1 1 (by simp only [ContinuousMap.coe_mk,Function.comp_apply,map_one])).choose_spec.1.1

omit [IsTopologicalGroup E] in
private theorem universalTargetLift_proj (u : Sl2UniversalCover) :
    C.proj (universalTargetLift C hC f hf u) = f (sl2UniversalCoverProjection u) :=
  congrFun (hC.existsUnique_continuousMap_lifts
    ⟨f ∘ sl2UniversalCoverProjection,hf.comp sl2UniversalProjection_isCoveringMap.continuous⟩
    1 1 (by simp only [ContinuousMap.coe_mk,Function.comp_apply,map_one])).choose_spec.1.2 u

private theorem universalTargetLift_mul (u v : Sl2UniversalCover) :
    universalTargetLift C hC f hf (u*v) =
      universalTargetLift C hC f hf u * universalTargetLift C hC f hf v := by
  have h := hC.eq_of_comp_eq
    (g₁ := fun x : Sl2UniversalCover × Sl2UniversalCover ↦ universalTargetLift C hC f hf (x.1*x.2))
    (g₂ := fun x : Sl2UniversalCover × Sl2UniversalCover ↦
      universalTargetLift C hC f hf x.1 * universalTargetLift C hC f hf x.2)
    ((universalTargetLift C hC f hf).continuous.comp continuous_mul)
    (((universalTargetLift C hC f hf).continuous.comp continuous_fst).mul
      ((universalTargetLift C hC f hf).continuous.comp continuous_snd)) (a := (1,1))
    (by funext x; simp only [Function.comp_apply,universalTargetLift_proj,map_mul])
    (by simp only [universalTargetLift_one,mul_one])
  exact congrFun h (u,v)

private def universalTargetHom : Sl2UniversalCover →* E where
  toFun := universalTargetLift C hC f hf
  map_one' := universalTargetLift_one C hC f hf
  map_mul' := universalTargetLift_mul C hC f hf

private theorem fourPi_le_target_kernel : sl2FourPiSubgroup ≤ (universalTargetHom C hC f hf).ker := by
  apply Subgroup.zpowers_le.mpr
  have hproj : C.proj (universalTargetHom C hC f hf (sl2UniversalRotation (2*Real.pi))) = 1 := by
    change C.proj (universalTargetLift C hC f hf _) = 1
    rw [universalTargetLift_proj]
    have hz : sl2UniversalCoverProjection (sl2UniversalRotation (2*Real.pi)) = 1 :=
      (sl2UniversalCoverProjection_kernel_iff _).mpr ⟨1,by simp⟩
    rw [hz,map_one]
  have hrot : sl2UniversalRotation (4*Real.pi) =
      sl2UniversalRotation (2*Real.pi) * sl2UniversalRotation (2*Real.pi) := by
    rw [← sl2UniversalRotation_add]
    congr 1
    ring
  change universalTargetHom C hC f hf (sl2UniversalRotation (4*Real.pi)) = 1
  rw [hrot,map_mul]
  rcases (C.kernel_iff _).mp hproj with h | h
  · rw [h,one_mul]
  · rw [h,C.z_mul_z]

private def quotientTargetHom : Sl2UniversalCover ⧸ sl2FourPiSubgroup →* E :=
  QuotientGroup.lift sl2FourPiSubgroup (universalTargetHom C hC f hf)
    (fourPi_le_target_kernel C hC f hf)

private theorem continuous_quotientTargetHom : Continuous (quotientTargetHom C hC f hf) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact (universalTargetLift C hC f hf).continuous

private theorem quotientTargetHom_proj (u : Sl2UniversalCover ⧸ sl2FourPiSubgroup) :
    C.proj (quotientTargetHom C hC f hf u) = f (sl2DoubleCover.proj u) := by
  induction u using QuotientGroup.induction_on with
  | H u => exact universalTargetLift_proj C hC f hf u

include hC hf in
/-- Every actual continuous homomorphism from the real special linear group
lifts uniquely from the constructed connected double cover through a given
topological central double cover. The lift is a continuous group homomorphism.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
theorem existsUnique_rankOneCoverLift :
    ∃! F : (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E,
      Continuous F ∧ C.proj.comp F = f.comp sl2DoubleCover.proj := by
  refine ⟨quotientTargetHom C hC f hf, ⟨continuous_quotientTargetHom C hC f hf,?_⟩,?_⟩
  · ext u
    exact quotientTargetHom_proj C hC f hf u
  · intro F hF
    have h := hC.eq_of_comp_eq hF.1 (continuous_quotientTargetHom C hC f hf)
      (a := 1)
      (by
        funext u
        change C.proj (F u) = C.proj (quotientTargetHom C hC f hf u)
        rw [quotientTargetHom_proj]
        exact DFunLike.congr_fun hF.2 u)
      (by simp only [map_one])
    exact MonoidHom.ext (congrFun h)

section Smooth

open scoped Manifold ContDiff

variable {EG HG EE HE : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  [NormedAddCommGroup EE] [NormedSpace ℝ EE] [TopologicalSpace HE]
  {IG : ModelWithCorners ℝ EG HG} {IE : ModelWithCorners ℝ EE HE}
  [ChartedSpace HG G] [ChartedSpace HE E]

include hC in
/-- A smooth linear rank-one homomorphism lifts uniquely to a smooth
homomorphism from the constructed source double cover, provided the actual
target projection is a local diffeomorphism for the specified target atlas.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
theorem existsUnique_smooth_rankOneCoverLift
    (hlocal : IsLocalDiffeomorph IE IG ∞ (C.proj : E → G))
    (hfs : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ f) :
    ∃! F : (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E,
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IE ∞ F ∧ C.proj.comp F = f.comp sl2DoubleCover.proj := by
  obtain ⟨F,hF,hu⟩ := existsUnique_rankOneCoverLift C hC f hfs.continuous
  refine ⟨F,⟨?_,hF.2⟩,fun F' hF' ↦ hu F' ⟨hF'.1.continuous,hF'.2⟩⟩
  have hcomp : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ ((C.proj : E → G) ∘ F) := by
    change ContMDiff _ _ ∞ (C.proj.comp F)
    rw [hF.2]
    exact hfs.comp contMDiff_sl2DoubleCoverProjection
  intro x
  have h := (hlocal (F x)).localInverse_contMDiffAt.comp x hcomp.contMDiffAt
  apply h.congr_of_eventuallyEq
  filter_upwards [(hlocal (F x)).localInverse_eventuallyEq_left.comp_tendsto
    (hF.1.tendsto x)] with y hy
  exact hy.symm

end Smooth

end Langlands.RealCoveringGroups

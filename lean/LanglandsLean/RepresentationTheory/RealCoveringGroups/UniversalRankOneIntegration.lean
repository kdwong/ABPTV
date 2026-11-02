import LieGroups.LieII
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2LieAlgebra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverFactorization

/-!
# Universal integration of rank-one Lie homomorphisms

The home node is `unitary_shimura.rank_one_lie_integration`, in
`RepresentationTheory.RealCoveringGroups`. This supplies Lie-theoretic
foundations for the integration paragraph following ABPTV (4.3), p. 710.

Lie's second theorem is reused from the pinned external `LieGroups.LieII`
development, with its transitive proofs checked against Lean 4.33. The
source is the existing simply connected `Sl2UniversalCover`, with its
original group law, topology, and projection onto Ma's original `RealSL 2`.
The covering atlas is the existing pullback construction. No integrating
group homomorphism is assumed.

## Conversion glossary

`sl2UniversalTangentLieEquiv` is the actual projection differential followed
by the existing matrix tangent Lie equivalence. `universalRankOneHom` is
the unique smooth homomorphism whose differential is the prescribed Lie
homomorphism composed with that equivalence; its definition chooses the
integration already proved to exist by Lie II. Tangent fibres are the
original manifold fibres. Their model-space identifications at group
identities are the same identifications used by the existing differential
theorems.

Descent to the original real SL2 is equivalent to killing the original
two-pi rotation. The equivalence does not prove that this period vanishes
for the original algebraic group, nor the algebraic coroot comparison.
It is not a witness for the full root-rotation theorem.
-/

noncomputable section
open scoped Manifold ContDiff
namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false

local instance universalRankOneMinSmoothnessLEInfty :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

/-- The covering atlas on the original universal covering group, pulled back through its actual projection.

Blueprint: unitary_shimura.rank_one_lie_integration
-/
instance sl2UniversalCoverChartedSpace :
    ChartedSpace (ℝ × ℝ × ℝ) Sl2UniversalCover :=
  sl2CoverChartedSpace sl2UniversalCoverProjection sl2UniversalProjection_isCoveringMap

/-- The original universal covering group is a smooth manifold for the pulled-back atlas.

Blueprint: unitary_shimura.rank_one_lie_integration
-/
instance sl2UniversalCoverIsManifold :
    IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Sl2UniversalCover :=
  sl2Cover_isManifold sl2UniversalCoverProjection sl2UniversalProjection_isCoveringMap

/-- The original universal covering group law is smooth for the pulled-back atlas.

Blueprint: unitary_shimura.rank_one_lie_integration
-/
instance sl2UniversalCoverLieGroup :
    LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Sl2UniversalCover :=
  sl2Cover_lieGroup sl2UniversalCoverProjection sl2UniversalProjection_isCoveringMap

/-- The original universal covering projection is smooth.

Blueprint: unitary_shimura.rank_one_lie_integration
-/
theorem contMDiff_sl2UniversalCoverProjection :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ sl2UniversalCoverProjection :=
  contMDiff_sl2CoverProjection sl2UniversalCoverProjection sl2UniversalProjection_isCoveringMap

/-- The original universal covering projection is a smooth local diffeomorphism.

Blueprint: unitary_shimura.rank_one_lie_integration
-/
theorem sl2UniversalCoverProjection_isLocalDiffeomorph :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ sl2UniversalCoverProjection :=
  sl2Cover_isLocalDiffeomorph sl2UniversalCoverProjection sl2UniversalProjection_isCoveringMap

/-- The actual universal-cover differential, followed by the existing matrix tangent isomorphism, is a Lie algebra isomorphism.

Blueprint: unitary_shimura.rank_one_lie_integration
-/
def sl2UniversalTangentLieEquiv :
    GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) Sl2UniversalCover ≃ₗ⁅ℝ⁆
      LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  (LieEquiv.ofBijective
    (LieGroups.homLieHom sl2UniversalCoverProjection contMDiff_sl2UniversalCoverProjection)
    (sl2UniversalCoverProjection_isLocalDiffeomorph.mfderivToContinuousLinearEquiv
      (by simp) (1 : Sl2UniversalCover)).bijective).trans sl2TangentLieEquiv

/-- The universal tangent isomorphism evaluates the actual projection differential and the existing matrix tangent isomorphism.

Blueprint: unitary_shimura.rank_one_lie_integration
-/
@[simp] theorem sl2UniversalTangentLieEquiv_apply
    (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) Sl2UniversalCover) :
    sl2UniversalTangentLieEquiv X = sl2TangentLieEquiv
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        sl2UniversalCoverProjection 1 X) := rfl

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G]

/-- The unique smooth homomorphism from the original simply connected covering group integrating the prescribed rank-one Lie homomorphism.

Blueprint: unitary_shimura.rank_one_lie_integration
-/
def universalRankOneHom
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G) :
    Sl2UniversalCover →* G :=
  (LieGroups.integrateLieHom (φ.comp sl2UniversalTangentLieEquiv.toLieHom)).toMonoidHom

/-- The constructed integration is smooth.

Blueprint: unitary_shimura.rank_one_lie_integration
-/
theorem contMDiff_universalRankOneHom
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (universalRankOneHom φ) :=
  (LieGroups.integrateLieHom (φ.comp sl2UniversalTangentLieEquiv.toLieHom)).contMDiff

/-- The constructed integration has the prescribed actual differential.

Blueprint: unitary_shimura.rank_one_lie_integration
-/
theorem universalRankOneHom_mfderiv
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) Sl2UniversalCover) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (universalRankOneHom φ) 1 X =
      φ (sl2UniversalTangentLieEquiv X) :=
  DFunLike.congr_fun
    (LieGroups.integrateLieHom (φ.comp sl2UniversalTangentLieEquiv.toLieHom)).homLieHom_eq X

/-- Every smooth homomorphism on the original universal cover with the prescribed differential equals the constructed integration.

Blueprint: unitary_shimura.rank_one_lie_integration
-/
theorem universalRankOneHom_unique
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (F : Sl2UniversalCover →* G)
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ F)
    (hdf : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) Sl2UniversalCover,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I F 1 X = φ (sl2UniversalTangentLieEquiv X)) :
    F = universalRankOneHom φ := by
  apply LieGroups.hom_eq_of_homLieHom_eq F (universalRankOneHom φ) hF
    (contMDiff_universalRankOneHom φ)
  ext X
  exact (hdf X).trans (universalRankOneHom_mfderiv φ X).symm

/-- The constructed integration descends smoothly to the original real SL2 exactly when it kills the lifted two-pi rotation.

Blueprint: unitary_shimura.rank_one_lie_integration
-/
theorem universalRankOneHom_factors_iff
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G) :
    (∃ Φ : RealCoveringGroup.RealSL 2 →* G,
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ ∧
      Φ.comp sl2UniversalCoverProjection = universalRankOneHom φ) ↔
      universalRankOneHom φ (sl2UniversalRotation (2 * Real.pi)) = 1 := by
  constructor
  · rintro ⟨Φ, _, hΦ⟩
    have hq : sl2UniversalCoverProjection (sl2UniversalRotation (2 * Real.pi)) = 1 :=
      (sl2UniversalCoverProjection_kernel_iff _).mpr ⟨1, by simp⟩
    rw [← hΦ, MonoidHom.comp_apply, hq, map_one]
  · intro hperiod
    have hk : sl2UniversalCoverProjection.ker ≤ (universalRankOneHom φ).ker := by
      intro u hu
      obtain ⟨n, rfl⟩ := (sl2UniversalCoverProjection_kernel_iff u).mp hu
      change universalRankOneHom φ (sl2UniversalRotation (n * (2 * Real.pi))) = 1
      rw [← sl2UniversalRotation_zpow, map_zpow, hperiod, one_zpow]
    let Φ := sl2UniversalCoverProjection.liftOfSurjective sl2UniversalProjection_surjective
      ⟨universalRankOneHom φ, hk⟩
    have hd : Φ.comp sl2UniversalCoverProjection = universalRankOneHom φ :=
      congrArg Subtype.val
        ((sl2UniversalCoverProjection.liftOfSurjective sl2UniversalProjection_surjective).symm_apply_apply
          ⟨universalRankOneHom φ, hk⟩)
    refine ⟨Φ, ?_, hd⟩
    apply (contMDiff_iff_comp_of_surjective_isLocalDiffeomorph
      (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IU := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := I)
      sl2UniversalCoverProjection sl2UniversalProjection_surjective
      sl2UniversalCoverProjection_isLocalDiffeomorph Φ).mpr
    change ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (Φ.comp sl2UniversalCoverProjection)
    rw [hd]
    exact contMDiff_universalRankOneHom φ

/-- Every smooth descent of the constructed integration has the prescribed full differential on the original matrix SL2 group.

Blueprint: unitary_shimura.rank_one_lie_integration
-/
theorem universalRankOneHom_descent_mfderiv
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (Φ : RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ)
    (hd : Φ.comp sl2UniversalCoverProjection = universalRankOneHom φ)
    (Y : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ 1 Y = φ (sl2TangentLieEquiv Y) := by
  obtain ⟨X, hXproj⟩ := sl2UniversalTangentLieEquiv.surjective (sl2TangentLieEquiv Y)
  have hY : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      sl2UniversalCoverProjection 1 X = Y :=
    sl2TangentLieEquiv.injective hXproj
  rw [← hY]
  have hc := LieGroups.homLieDifferential_comp sl2UniversalCoverProjection Φ
    contMDiff_sl2UniversalCoverProjection hΦ
  rw [hd] at hc
  have hX := congrArg (fun A => A X) hc
  change mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (universalRankOneHom φ) 1 X =
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ 1
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) sl2UniversalCoverProjection 1 X) at hX
  rw [universalRankOneHom_mfderiv] at hX
  simpa only [sl2UniversalTangentLieEquiv_apply] using hX.symm

end Langlands.RealCoveringGroups

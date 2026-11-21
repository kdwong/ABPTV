import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACofactorRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADeterminantKernelAtlas
import LieGroups.LinearLieAlgebra

/-! # The rank-one plane inclusion in the real general linear group -/

noncomputable section

open Matrix LieAlgebra
open scoped ContDiff Manifold Matrix.Norms.Operator LieGroup

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley SpecialLinearCofactor

attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

variable {J L : Type*} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

local notation "M" => Matrix J J ℝ
local notation "G" => Matrix.GeneralLinearGroup J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "G₂" => RealCoveringGroup.RealSL 2
local notation "T₂" => LieAlgebra.SpecialLinear.sl (Fin 2) ℝ
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "H" => (GeneralLinearGroup.det.comp (K).subtype).ker
local notation "κ" => (H).subtype.comp (typeASpecialOrthogonalToDeterminantKernel (J := J))
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "Iₖ" => 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))
local notation "Iₛ[" j "]" => 𝓘(ℝ, ↥(specialLinearCofactorSpace j))

local instance planeSl2Regularity : LieGroup I₂ (minSmoothness ℝ 3) G₂ :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

local instance planeGeneralLinearRegularity : LieGroup Iₘ (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

/-- The original rank-one plane inclusion, with the identity on the
complement of the plane.

Blueprint: unitary_shimura.type_a_general_linear_plane_differential
-/
def typeAGeneralLinearPlaneInclusion (e : Fin 2 ⊕ L ≃ J) : G₂ →* G :=
  (SpecialLinearGroup.toGL : SL →* G).comp (typeASpecialLinearPlaneInclusion e)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The actual plane inclusion has the rank-one block differential and
its compact plane rotation has the normalized generator.

Blueprint: unitary_shimura.type_a_general_linear_plane_differential
-/
theorem exists_typeAGeneralLinearPlaneDifferential (j : J) (e : Fin 2 ⊕ L ≃ J) :
    let := typeAOrthogonalChartedSpace j
    let f := typeAGeneralLinearPlaneInclusion e
    ∃ φ : T₂ →ₗ⁅ℝ⁆ GroupLieAlgebra Iₘ G,
      ContMDiff I₂ Iₘ ∞ f ∧
      (∀ X : GroupLieAlgebra I₂ G₂, mfderiv I₂ Iₘ f 1 X = φ (sl2TangentLieEquiv X)) ∧
      (∀ Y : T₂, LieGroups.unitsLieAlgebraEquiv (φ Y) =
        (Matrix.fromBlocks Y.val 0 0 (0 : Matrix L L ℝ)).submatrix e.symm e.symm) ∧
      IsNormalizedRootRotation (IG := Iₘ) (IK := Iₖ) (K).subtype
        φ (fun t ↦ κ (typeACompactPlaneRotation e t)) := by
  intro atlas f
  let := atlas
  let u : SL →* G := SpecialLinearGroup.toGL
  let fₛ := typeASpecialLinearPlaneInclusion e
  let E : GroupLieAlgebra Iₘ G ≃ₗ⁅ℝ⁆ M := LieGroups.unitsLieAlgebraEquiv
  have hu : ContMDiff Iₛ[j] Iₘ ∞ u := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact contMDiff_specialLinearCofactor_val j
  have hfₛ := contMDiff_typeASpecialLinearPlaneInclusion_cofactor j e
  have hf : ContMDiff I₂ Iₘ ∞ f := hu.comp hfₛ
  let q := LieGroups.homLieHom f hf
  let φ := q.comp sl2TangentLieEquiv.symm.toLieHom
  have hdf (X : GroupLieAlgebra I₂ G₂) :
      mfderiv I₂ Iₘ f 1 X = φ (sl2TangentLieEquiv X) := by
    change mfderiv I₂ Iₘ f 1 X = q (sl2TangentLieEquiv.symm (sl2TangentLieEquiv X))
    rw [sl2TangentLieEquiv.symm_apply_apply]
    rfl
  obtain ⟨D, hD⟩ := exists_specialLinearCofactorLieEquiv_sl j
  obtain ⟨φₛ, hdfₛ, _⟩ := exists_typeACofactorPlaneRotation_from_differential j e
  have hblockₛ := typeACofactorPlaneDifferential_matrix j e D hD φₛ hdfₛ
  have huD (X : GroupLieAlgebra Iₛ[j] SL) :
      E (mfderiv Iₛ[j] Iₘ u 1 X) = (D X : M) := by
    have hv : ContMDiff Iₘ Iₘ ∞ (Units.val : G → M) := Units.contMDiff_val
    have h := mfderiv_comp_apply_of_eq (f := u) (g := Units.val) (x := (1 : SL))
      (hv.mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp)) (map_one u) X
    change mfderiv Iₛ[j] Iₘ (fun g : SL ↦ g.val) 1 X =
      mfderiv Iₘ Iₘ (Units.val : G → M) 1 (mfderiv Iₛ[j] Iₘ u 1 X) at h
    rw [← LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val] at h
    exact h.symm.trans ((mfderiv_specialLinearCofactor_val_one_apply j _).trans (hD X).symm)
  have hblock (Y : T₂) :
      E (φ Y) = (Matrix.fromBlocks Y.val 0 0 (0 : Matrix L L ℝ)).submatrix e.symm e.symm := by
    let X := sl2TangentLieEquiv.symm Y
    have hY : sl2TangentLieEquiv X = Y := sl2TangentLieEquiv.apply_symm_apply Y
    have hc := mfderiv_comp_apply_of_eq (f := fₛ) (g := u) (x := (1 : G₂))
      (hu.mdifferentiableAt (by simp)) (hfₛ.mdifferentiableAt (by simp)) (map_one fₛ) X
    change mfderiv I₂ Iₘ f 1 X = mfderiv Iₛ[j] Iₘ u 1 (mfderiv I₂ Iₛ[j] fₛ 1 X) at hc
    rw [hdf X, hdfₛ X, hY] at hc
    exact (congrArg E hc).trans ((huD _).trans (hblockₛ Y))
  refine ⟨φ, hf, hdf, hblock, ?_⟩
  refine ⟨(contMDiff_typeASpecialOrthogonal_inclusion j).comp
    (contMDiff_typeACompactPlaneRotation_cayley e), ?_, ?_, ?_⟩
  · change κ (typeACompactPlaneRotation e 0) = 1
    rw [typeACompactPlaneRotation_zero, map_one]
  · intro s t
    change κ (typeACompactPlaneRotation e (s + t)) =
      κ (typeACompactPlaneRotation e s) * κ (typeACompactPlaneRotation e t)
    rw [typeACompactPlaneRotation_add, map_mul]
  · have he : (fun t ↦ (K).subtype (κ (typeACompactPlaneRotation e t))) =
        fun t ↦ f (sl2Rotation t) := by
      funext t
      exact congrArg (SpecialLinearGroup.toGL : SL → G) (typeACompactPlaneRotation_projects e t)
    rw [he]
    exact (mfderiv_map_sl2Rotation f hf).trans
      ((hdf (sl2TangentLieEquiv.symm sl2CompactGenerator)).trans
        (congrArg φ (sl2TangentLieEquiv.apply_symm_apply sl2CompactGenerator)))

end Langlands.RealCoveringGroups

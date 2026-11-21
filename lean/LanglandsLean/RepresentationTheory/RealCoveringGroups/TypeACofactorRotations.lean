import LieGroups.HomomorphismLieAlgebra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialLinearCofactorChart
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2TangentSpace
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyRotations

/-! # The type A block inclusions in the cofactor atlas -/

noncomputable section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley SpecialLinearCofactor

variable {J β : Type*} [Fintype J] [DecidableEq J] [Fintype β] [DecidableEq β]

local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => specialLinearCofactorSpace
local notation "Iₗ" j => 𝓘(ℝ, ↥(S j))
local notation "A" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₖ" => 𝓘(ℝ, ↥A)
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)

/-- The rank-one block inclusion is smooth in the cofactor atlas.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem contMDiff_typeASpecialLinearPlaneInclusion_cofactor (j : J) (e : (Fin 2 ⊕ β) ≃ J) :
    ContMDiff I₂ (Iₗ j) ∞ (typeASpecialLinearPlaneInclusion e) := by
  apply contMDiff_into_specialLinearCofactor_of_entries
  intro a b
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  change ContMDiff I₂ 𝓘(ℝ, ℝ) ∞
    (fun g : RealCoveringGroup.RealSL 2 ↦
      (Matrix.fromBlocks g.val 0 0 (1 : Matrix β β ℝ)) (e.symm (e a)) (e.symm (e b)))
  simp only [Equiv.symm_apply_apply]
  rcases a with (a | a) <;> rcases b with (b | b)
  · exact contMDiff_sl2Entry a b
  · exact contMDiff_const
  · exact contMDiff_const
  · exact contMDiff_const

/-- The inclusion from the Cayley atlas into the cofactor atlas is smooth.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem contMDiff_specialOrthogonalToSpecialLinear_cofactor (j : J) :
    ContMDiff Iₖ (Iₗ j) ∞ (specialOrthogonalToSpecialLinear J) := by
  apply contMDiff_into_specialLinearCofactor_of_entries
  exact contMDiff_specialOrthogonalCayley_entry

local instance typeACofactorRegularity (j : J) : LieGroup (Iₗ j) (minSmoothness ℝ 3) SL :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

local instance typeACofactorSl2Regularity : LieGroup I₂ (minSmoothness ℝ 3) (RealCoveringGroup.RealSL 2) :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
/-- The standard compact rotation has the normalized generator of the
actual rank-one block differential.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem exists_typeACofactorPlaneRotation_from_differential (j : J) (e : (Fin 2 ⊕ β) ≃ J) :
    ∃ φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra (Iₗ j) SL,
      (∀ X : GroupLieAlgebra I₂ (RealCoveringGroup.RealSL 2),
        mfderiv I₂ (Iₗ j) (typeASpecialLinearPlaneInclusion e) 1 X = φ (sl2TangentLieEquiv X)) ∧
      IsNormalizedRootRotation (IG := Iₗ j) (IK := Iₖ) (specialOrthogonalToSpecialLinear J)
        φ (typeACompactPlaneRotation e) := by
  let : CompleteSpace ↥(S j) := FiniteDimensional.complete ℝ _
  let f := typeASpecialLinearPlaneInclusion e
  have hf : ContMDiff I₂ (Iₗ j) ∞ f := contMDiff_typeASpecialLinearPlaneInclusion_cofactor j e
  let q := LieGroups.homLieHom f hf
  let φ := q.comp sl2TangentLieEquiv.symm.toLieHom
  have hdf (X : GroupLieAlgebra I₂ (RealCoveringGroup.RealSL 2)) :
      mfderiv I₂ (Iₗ j) f 1 X = φ (sl2TangentLieEquiv X) := by
    change mfderiv I₂ (Iₗ j) f 1 X = q (sl2TangentLieEquiv.symm (sl2TangentLieEquiv X))
    rw [sl2TangentLieEquiv.symm_apply_apply]
    rfl
  refine ⟨φ, hdf, contMDiff_typeACompactPlaneRotation_cayley e, typeACompactPlaneRotation_zero e,
    typeACompactPlaneRotation_add e, ?_⟩
  change @Eq (S j)
    (mfderiv 𝓘(ℝ, ℝ) (Iₗ j) (fun t ↦ specialOrthogonalToSpecialLinear J (typeACompactPlaneRotation e t)) 0 1)
    (φ sl2CompactGenerator)
  have he : (fun t ↦ specialOrthogonalToSpecialLinear J (typeACompactPlaneRotation e t)) =
      (fun t ↦ f (sl2Rotation t)) := funext (typeACompactPlaneRotation_projects e)
  exact (congrArg (fun v : ℝ → SL ↦
    (mfderiv 𝓘(ℝ, ℝ) (Iₗ j) v 0 1 : S j)) he).trans
    ((mfderiv_map_sl2Rotation f hf).trans
      ((hdf (sl2TangentLieEquiv.symm sl2CompactGenerator)).trans
        (congrArg φ (sl2TangentLieEquiv.apply_symm_apply sl2CompactGenerator))))

local notation "M" => Matrix J J ℝ
local notation "Iₘ" => 𝓘(ℝ, M)

local instance typeACofactorMatrixChartedSpace : ChartedSpace M M := chartedSpaceSelf M

private theorem mfderiv_cofactorEntry_eq_matrix (j a b : J)
    (D : GroupLieAlgebra (Iₗ j) SL ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl J ℝ)
    (hD : ∀ X : GroupLieAlgebra (Iₗ j) SL,
      (D X : M) = ((show S j from X) : M) - ((show S j from X) : M).trace • Matrix.single j j 1)
    (X : GroupLieAlgebra (Iₗ j) SL) :
    mfderiv (Iₗ j) 𝓘(ℝ, ℝ) (fun g : SL ↦ g.val a b) 1 X = (D X : M) a b := by
  let L : M →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap
  have hL : ContMDiff Iₘ 𝓘(ℝ, ℝ) ∞ L := L.contDiff.contMDiff
  have h := mfderiv_comp_apply (I := Iₗ j) (I' := Iₘ) (I'' := 𝓘(ℝ, ℝ))
    (1 : SL) (hL.mdifferentiableAt (by simp))
    ((contMDiff_specialLinearCofactor_val j).mdifferentiableAt (by simp)) X
  change mfderiv (Iₗ j) 𝓘(ℝ, ℝ) (fun g : SL ↦ g.val a b) 1 X =
    mfderiv Iₘ 𝓘(ℝ, ℝ) L ((1 : SL).val)
      (mfderiv (Iₗ j) Iₘ (fun g : SL ↦ g.val) 1 X) at h
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact h.trans (congrArg L ((mfderiv_specialLinearCofactor_val_one_apply j
    (show S j from X)).trans (hD X).symm))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The matrix Lie-algebra coordinate of the block differential is the
rank-one matrix extended by zero on the complementary coordinates.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem typeACofactorPlaneDifferential_matrix (j : J) (e : (Fin 2 ⊕ β) ≃ J)
    (D : GroupLieAlgebra (Iₗ j) SL ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl J ℝ)
    (hD : ∀ X : GroupLieAlgebra (Iₗ j) SL,
      (D X : M) = ((show S j from X) : M) - ((show S j from X) : M).trace • Matrix.single j j 1)
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra (Iₗ j) SL)
    (hdf : ∀ X : GroupLieAlgebra I₂ (RealCoveringGroup.RealSL 2),
      mfderiv I₂ (Iₗ j) (typeASpecialLinearPlaneInclusion e) 1 X = φ (sl2TangentLieEquiv X))
    (Y : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    (D (φ Y) : M) = (Matrix.fromBlocks Y.val 0 0 (0 : Matrix β β ℝ)).submatrix e.symm e.symm := by
  let f := typeASpecialLinearPlaneInclusion e
  let X := sl2TangentLieEquiv.symm Y
  have hX : sl2TangentLieEquiv X = Y := sl2TangentLieEquiv.apply_symm_apply Y
  have hφ : (mfderiv I₂ (Iₗ j) f 1 X : S j) = φ Y :=
    (hdf X).trans (congrArg φ hX)
  ext i k
  obtain ⟨a, rfl⟩ := e.surjective i
  obtain ⟨b, rfl⟩ := e.surjective k
  have hcomp := mfderiv_comp_apply_of_eq (I := I₂) (I' := Iₗ j) (I'' := 𝓘(ℝ, ℝ))
    (x := (1 : RealCoveringGroup.RealSL 2)) (f := f)
    (g := fun g : SL ↦ g.val (e a) (e b))
    ((contMDiff_specialLinearCofactor_entry j (e a) (e b)).mdifferentiableAt (by simp))
    ((contMDiff_typeASpecialLinearPlaneInclusion_cofactor j e).mdifferentiableAt (by simp))
    (map_one f) X
  change mfderiv I₂ 𝓘(ℝ, ℝ) (fun g : RealCoveringGroup.RealSL 2 ↦ (f g).val (e a) (e b)) 1 X =
    mfderiv (Iₗ j) 𝓘(ℝ, ℝ) (fun g : SL ↦ g.val (e a) (e b)) 1
      (mfderiv I₂ (Iₗ j) f 1 X) at hcomp
  have hev := (hcomp.trans (congrArg
    (fun V : S j ↦ mfderiv (Iₗ j) 𝓘(ℝ, ℝ) (fun g : SL ↦ g.val (e a) (e b)) 1 V) hφ)).trans
      (mfderiv_cofactorEntry_eq_matrix j (e a) (e b) D hD (φ Y))
  rw [← hev]
  have hfun : (fun g : RealCoveringGroup.RealSL 2 ↦ (f g).val (e a) (e b)) =
      (fun g : RealCoveringGroup.RealSL 2 ↦ (Matrix.fromBlocks g.val 0 0 (1 : Matrix β β ℝ)) a b) := by
    funext g
    change (Matrix.fromBlocks g.val 0 0 (1 : Matrix β β ℝ)) (e.symm (e a)) (e.symm (e b)) = _
    simp only [Equiv.symm_apply_apply]
  rw [hfun, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases a with (a | a) <;> rcases b with (b | b)
  · change mfderiv I₂ 𝓘(ℝ, ℝ) (fun g : RealCoveringGroup.RealSL 2 ↦ g.val a b) 1 X = Y.val a b
    exact (mfderiv_sl2Entry_one a b X).trans (congrArg (fun V : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ↦
      V.val a b) hX)
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, mfderiv_const, _root_.zero_apply]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mfderiv_const, _root_.zero_apply]
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mfderiv_const, _root_.zero_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The cofactor Lie algebra comparison realizes all plane differentials
by their rank-one matrix blocks and gives their corresponding compact
one-parameter subgroups.

Blueprint: unitary_shimura.type_a_compact_plane_rotation
-/
theorem exists_typeACofactorRankOneMatrixFamily (j : J) :
    ∃ D : GroupLieAlgebra (Iₗ j) SL ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl J ℝ,
      (∀ X : GroupLieAlgebra (Iₗ j) SL,
        (D X : M) = ((show S j from X) : M) - ((show S j from X) : M).trace • Matrix.single j j 1) ∧
      ∀ e : (Fin 2 ⊕ β) ≃ J,
        ∃ φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra (Iₗ j) SL,
          (∀ Y : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ,
            (D (φ Y) : M) = (Matrix.fromBlocks Y.val 0 0 (0 : Matrix β β ℝ)).submatrix e.symm e.symm) ∧
          IsNormalizedRootRotation (IG := Iₗ j) (IK := Iₖ) (specialOrthogonalToSpecialLinear J)
            φ (typeACompactPlaneRotation e) := by
  obtain ⟨D, hD⟩ := exists_specialLinearCofactorLieEquiv_sl j
  refine ⟨D, hD, fun e ↦ ?_⟩
  obtain ⟨φ, hdf, hrot⟩ := exists_typeACofactorPlaneRotation_from_differential j e
  exact ⟨φ, typeACofactorPlaneDifferential_matrix j e D hD φ hdf, hrot⟩

end Langlands.RealCoveringGroups

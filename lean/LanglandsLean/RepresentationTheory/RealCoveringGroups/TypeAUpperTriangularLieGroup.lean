import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalInducingCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnitsAlgebraDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADeterminantKernelAtlas
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATriangularOrthogonalFactors
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix

/-! # The units atlas on the actual upper triangular subgroup -/

noncomputable section

open Matrix Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "M" => Matrix J J ℝ
local notation "G" => Matrix.GeneralLinearGroup J ℝ
local notation "B" => typeAUpperTriangularSubgroup J
local notation "A" => Matrix.blockTriangularSubalgebra ℝ ℝ (id : J → J)
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "Iᵦ" => 𝓘(ℝ, ↥A)

local instance typeAUpperTriangularComplete : CompleteSpace ↥A :=
  (isClosed_setOfPred_blockTriangular (R := ℝ) (b := (id : J → J))).completeSpace_coe

local instance typeAUpperTriangularUnitsChart : ChartedSpace ↥A (↥A)ˣ :=
  @Units.instChartedSpace ↥A (Subalgebra.normedRing (A)) typeAUpperTriangularComplete

/-- Units of the triangular matrix subalgebra identify with the original
upper triangular subgroup by the same matrix and inverse matrix.

Blueprint: unitary_shimura.type_a_upper_triangular_lie_group
-/
def typeAUpperTriangularUnitsEquiv : (↥A)ˣ ≃* B where
  toFun u := ⟨Units.map (A).val.toMonoidHom u, u.val.property⟩
  invFun g :=
    ⟨⟨g.val.val, g.property⟩, ⟨g.val.inv, ((g⁻¹ : B).property)⟩,
      Subtype.ext g.val.val_inv, Subtype.ext g.val.inv_val⟩
  left_inv _ := Units.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' u v := Subtype.ext (map_mul (Units.map (A).val.toMonoidHom) u v)

set_option backward.isDefEq.respectTransparency false in
/-- The upper triangular units identification respects the inherited
topologies on the original matrix groups.

Blueprint: unitary_shimura.type_a_upper_triangular_lie_group
-/
def typeAUpperTriangularUnitsHomeomorph : (↥A)ˣ ≃ₜ B := by
  let e := typeAUpperTriangularUnitsEquiv (J := J)
  refine ⟨e.toEquiv, ?_, ?_⟩
  · change Continuous (e : (↥A)ˣ → B)
    apply continuous_induced_rng.mpr
    exact Units.continuous_iff.mpr
      ⟨continuous_subtype_val.comp Units.continuous_val,
        continuous_subtype_val.comp Units.continuous_coe_inv⟩
  · change Continuous (e.symm : B → (↥A)ˣ)
    apply Units.continuous_iff.mpr
    exact ⟨continuous_induced_rng.mpr (Units.continuous_val.comp continuous_subtype_val),
      continuous_induced_rng.mpr (Units.continuous_coe_inv.comp continuous_subtype_val)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original upper triangular subgroup carries the atlas of its
triangular matrix units. -/
@[instance_reducible]
def typeAUpperTriangularChartedSpace : ChartedSpace ↥A B := by
  letI : ChartedSpace ↥A (↥A)ˣ := typeAUpperTriangularUnitsChart
  exact localHomeomorphPullbackChartedSpace (V := ↥A)
    (typeAUpperTriangularUnitsHomeomorph (J := J)).symm.isLocalHomeomorph

set_option backward.isDefEq.respectTransparency false in
/-- The inherited atlas makes the original upper triangular subgroup a
real Lie group.

Blueprint: unitary_shimura.type_a_upper_triangular_lie_group
-/
theorem lieGroup_typeAUpperTriangular :
    let := typeAUpperTriangularChartedSpace (J := J)
    LieGroup Iᵦ ∞ B :=
  localHomeomorphPullback_lieGroup (V := ↥A)
    (typeAUpperTriangularUnitsEquiv (J := J)).symm.toMonoidHom
    (typeAUpperTriangularUnitsHomeomorph (J := J)).symm.isLocalHomeomorph

set_option backward.isDefEq.respectTransparency false in
/-- In the units atlas the original upper triangular inclusion is smooth.

Blueprint: unitary_shimura.type_a_upper_triangular_lie_group
-/
theorem contMDiff_typeAUpperTriangular_subtype :
    let := typeAUpperTriangularChartedSpace (J := J)
    ContMDiff Iᵦ Iₘ ∞ ((B).subtype : B → G) := by
  let := typeAUpperTriangularChartedSpace (J := J)
  let e := typeAUpperTriangularUnitsEquiv (J := J)
  have he : ContMDiff Iᵦ Iᵦ ∞ (e.symm : B → (↥A)ˣ) :=
    (localHomeomorphPullback_isLocalDiffeomorph (V := ↥A)
      (typeAUpperTriangularUnitsHomeomorph (J := J)).symm.isLocalHomeomorph).contMDiff
  have hu := (contMDiff_units_map_and_differential (A).val).1
  have h := hu.comp he
  have hfun : (Units.map (A).val.toMonoidHom) ∘ e.symm = ((B).subtype : B → G) :=
    funext fun g ↦ congrArg Subtype.val (e.apply_symm_apply g)
  rwa [hfun] at h

set_option backward.isDefEq.respectTransparency false in
/-- The upper triangular atlas tests smoothness on the underlying matrix map.

Blueprint: unitary_shimura.type_a_upper_triangular_lie_group
-/
theorem contMDiff_into_typeAUpperTriangular_iff
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] (f : X → B) :
    let := typeAUpperTriangularChartedSpace (J := J)
    ContMDiff I Iᵦ ∞ f ↔ ContMDiff I Iₘ ∞ (fun x ↦ (f x).val.val) := by
  let := typeAUpperTriangularChartedSpace (J := J)
  let e := typeAUpperTriangularUnitsHomeomorph (J := J)
  constructor
  · intro h
    exact Units.contMDiff_val.comp (contMDiff_typeAUpperTriangular_subtype.comp h)
  · intro h
    let ι := (A).val.toLinearMap
    obtain ⟨R, hR⟩ := ι.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have hmatrix : ContMDiff I Iᵦ ∞ ((Units.val : (↥A)ˣ → ↥A) ∘ e.symm ∘ f) := by
      apply (R.toContinuousLinearMap.contMDiff.comp h).congr
      intro x
      exact (LinearMap.congr_fun hR ((e.symm (f x)).val)).symm
    have hu := ContMDiff.of_comp_isOpenEmbedding
      (Units.isOpenEmbedding_val (R := ↥A)) hmatrix
    intro x
    apply (contMDiffAt_into_pullback (V := ↥A) e.symm.isLocalHomeomorph).mpr
    have hc : Continuous f := e.continuous.comp hu.continuous |>.congr fun y ↦
      e.apply_symm_apply (f y)
    exact ⟨hc.continuousAt, hu.contMDiffAt⟩

open scoped SpecialOrthogonalCayley

local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "V" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ))

set_option backward.isDefEq.respectTransparency false in
/-- Reverse Gram–Schmidt gives smooth maps into the two original subgroups.

Blueprint: unitary_shimura.type_a_upper_triangular_lie_group
-/
theorem exists_typeASmoothTriangularOrthogonalFactors (j : J) :
    let := typeAUpperTriangularChartedSpace (J := J)
    let := typeAOrthogonalChartedSpace j
    ∃ (b : G → B) (k : G → K), ContMDiff Iₘ Iᵦ ∞ b ∧
      ContMDiff Iₘ 𝓘(ℝ, V) ∞ k ∧ ∀ g, (b g : G) * (k g : G) = g := by
  intro _ _
  obtain ⟨b, q, hb, hq, hfac⟩ := exists_typeATriangularOrthogonalFactors (J := J)
  let b' (g : G) : B := ⟨b g, (hfac g).1⟩
  let q' (g : G) : K := ⟨q g, (hfac g).2.1⟩
  exact ⟨b', q',
    (contMDiff_into_typeAUpperTriangular_iff b').mpr (Units.contMDiff_val.comp hb),
    (contMDiff_into_typeAOrthogonalCayley_iff j q').mpr (Units.contMDiff_val.comp hq),
    fun g ↦ (hfac g).2.2⟩

open scoped LieGroup

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- The original triangular inclusion differential has precisely the
upper triangular matrices as its image in units tangent coordinates.

Blueprint: unitary_shimura.type_a_upper_triangular_lie_group
-/
theorem typeAUpperTriangular_differential_mem_iff :
    let := typeAUpperTriangularChartedSpace (J := J)
    ∀ X : M, X.IsUpperTriangular ↔
      ∃ Y : TangentSpace Iᵦ (1 : B), LieGroups.lieAlgebraModelEquiv (I := Iₘ)
        (mfderiv Iᵦ Iₘ ((B).subtype : B → G) 1 Y) = X := by
  intro atlas X
  let := atlas
  let e := typeAUpperTriangularUnitsEquiv (J := J)
  let u := Units.map (A).val.toMonoidHom
  let E : TangentSpace Iₘ (1 : G) ≃L[ℝ] M := LieGroups.lieAlgebraModelEquiv
  let F : TangentSpace Iᵦ (1 : (↥A)ˣ) ≃L[ℝ] ↥A := LieGroups.lieAlgebraModelEquiv
  have he : IsLocalDiffeomorph Iᵦ Iᵦ ∞ (e.symm : B → (↥A)ˣ) :=
    localHomeomorphPullback_isLocalDiffeomorph
      (typeAUpperTriangularUnitsHomeomorph (J := J)).symm.isLocalHomeomorph
  have h₁ : e.symm (1 : B) = 1 := e.symm.map_one
  have hsurj : Function.Surjective (mfderiv Iᵦ Iᵦ e.symm (1 : B)) :=
    (he.mfderivToContinuousLinearEquiv (by simp) (1 : B)).surjective
  obtain ⟨hu, hdu⟩ := contMDiff_units_map_and_differential (A).val
  have hfun : u ∘ e.symm = ((B).subtype : B → G) :=
    funext fun g ↦ congrArg Subtype.val (e.apply_symm_apply g)
  have hcoord (Y : TangentSpace Iᵦ (1 : B)) :
      E (mfderiv Iᵦ Iₘ ((B).subtype : B → G) 1 Y) =
        (F (mfderiv Iᵦ Iᵦ e.symm (1 : B) Y) : M) := by
    have h := mfderiv_comp_apply_of_eq (f := e.symm) (g := u) (x := (1 : B))
      (hu.mdifferentiableAt (by simp)) (he.contMDiff.mdifferentiableAt (by simp)) h₁ Y
    rw [hfun] at h
    rw [h]
    exact hdu (mfderiv Iᵦ Iᵦ e.symm (1 : B) Y)
  constructor
  · intro hX
    let X' : ↥A := ⟨X, hX⟩
    obtain ⟨Y, hY⟩ := hsurj (F.symm X')
    refine ⟨Y, (hcoord Y).trans ?_⟩
    rw [hY, F.apply_symm_apply]
  · rintro ⟨Y, rfl⟩
    rw [hcoord]
    exact (F (mfderiv Iᵦ Iᵦ e.symm (1 : B) Y)).property

end Langlands.RealCoveringGroups

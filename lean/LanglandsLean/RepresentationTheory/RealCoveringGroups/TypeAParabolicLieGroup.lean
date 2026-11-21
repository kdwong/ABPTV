import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicLeviRetraction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAUpperTriangularLieGroup

/-! # Real Lie subgroups associated to the ordered matrix parabolic -/

noncomputable section

open Matrix Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "Mat" => Matrix J J ℝ
local notation "G" => Matrix.GeneralLinearGroup J ℝ
local notation "Iₘ" => 𝓘(ℝ, Mat)
local notation "P[" m "]" => cocharacterMatrixStabilizer (B := ℝ) (m)
local notation "L[" m "]" => typeAParabolicLeviSubgroup (m)
local notation "A[" m "]" => Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : J ↦ -(m) i)
local notation "D[" m "]" => (A[m] ⊓ A[fun i ↦ -m i])

section MatrixSubalgebras

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] [CompleteSpace R]
variable (A : Subalgebra ℝ R) (S : Subgroup Rˣ)
  (hS : ∀ g : Rˣ, g ∈ S ↔ g.val ∈ A ∧ g.inv ∈ A)

local instance subalgebraComplete : CompleteSpace ↥A := FiniteDimensional.complete ℝ ↥A

local instance subalgebraUnitsChart : ChartedSpace ↥A (↥A)ˣ :=
  @Units.instChartedSpace ↥A (Subalgebra.normedRing A) (subalgebraComplete A)

local notation "Iₐ" => 𝓘(ℝ, ↥A)

private def matrixSubalgebraUnitsEquiv : (↥A)ˣ ≃* S where
  toFun u := ⟨Units.map A.val.toMonoidHom u, (hS _).mpr ⟨u.val.property, u.inv.property⟩⟩
  invFun g :=
    ⟨⟨g.val.val, ((hS g.val).mp g.property).1⟩, ⟨g.val.inv, ((hS g.val).mp g.property).2⟩,
      Subtype.ext g.val.val_inv, Subtype.ext g.val.inv_val⟩
  left_inv _ := Units.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' u v := Subtype.ext (map_mul (Units.map A.val.toMonoidHom) u v)

set_option backward.isDefEq.respectTransparency false in
private def matrixSubalgebraUnitsHomeomorph : (↥A)ˣ ≃ₜ S := by
  let e := matrixSubalgebraUnitsEquiv A S hS
  refine ⟨e.toEquiv, ?_, ?_⟩
  · change Continuous (e : (↥A)ˣ → S)
    apply continuous_induced_rng.mpr
    exact Units.continuous_iff.mpr
      ⟨continuous_subtype_val.comp Units.continuous_val,
        continuous_subtype_val.comp Units.continuous_coe_inv⟩
  · change Continuous (e.symm : S → (↥A)ˣ)
    apply Units.continuous_iff.mpr
    exact ⟨continuous_induced_rng.mpr (Units.continuous_val.comp continuous_subtype_val),
      continuous_induced_rng.mpr (Units.continuous_coe_inv.comp continuous_subtype_val)⟩

set_option backward.isDefEq.respectTransparency false in
@[instance_reducible]
private def matrixSubalgebraUnitsChartedSpace : ChartedSpace ↥A S :=
  localHomeomorphPullbackChartedSpace (V := ↥A)
    (matrixSubalgebraUnitsHomeomorph A S hS).symm.isLocalHomeomorph

set_option backward.isDefEq.respectTransparency false in
omit [CompleteSpace R] in
private theorem lieGroup_matrixSubalgebraUnits :
    let := matrixSubalgebraUnitsChartedSpace A S hS
    LieGroup Iₐ ∞ S :=
  localHomeomorphPullback_lieGroup (V := ↥A)
    (matrixSubalgebraUnitsEquiv A S hS).symm.toMonoidHom
    (matrixSubalgebraUnitsHomeomorph A S hS).symm.isLocalHomeomorph

set_option backward.isDefEq.respectTransparency false in
private theorem contMDiff_matrixSubalgebraUnits_subtype :
    let := matrixSubalgebraUnitsChartedSpace A S hS
    ContMDiff Iₐ 𝓘(ℝ, R) ∞ (S.subtype : S → Rˣ) := by
  let := matrixSubalgebraUnitsChartedSpace A S hS
  let e := matrixSubalgebraUnitsEquiv A S hS
  have he : ContMDiff Iₐ Iₐ ∞ (e.symm : S → (↥A)ˣ) :=
    (localHomeomorphPullback_isLocalDiffeomorph (V := ↥A)
      (matrixSubalgebraUnitsHomeomorph A S hS).symm.isLocalHomeomorph).contMDiff
  have hu := (contMDiff_units_map_and_differential A.val).1
  have h := hu.comp he
  have hfun : (Units.map A.val.toMonoidHom) ∘ e.symm = (S.subtype : S → Rˣ) :=
    funext fun g ↦ congrArg Subtype.val (e.apply_symm_apply g)
  rwa [hfun] at h

set_option backward.isDefEq.respectTransparency false in
private theorem contMDiff_into_matrixSubalgebraUnits_iff
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] (f : X → S) :
    let := matrixSubalgebraUnitsChartedSpace A S hS
    ContMDiff I Iₐ ∞ f ↔ ContMDiff I 𝓘(ℝ, R) ∞ (fun x ↦ (f x).val.val) := by
  let := matrixSubalgebraUnitsChartedSpace A S hS
  let e := matrixSubalgebraUnitsHomeomorph A S hS
  constructor
  · intro h
    exact Units.contMDiff_val.comp ((contMDiff_matrixSubalgebraUnits_subtype A S hS).comp h)
  · intro h
    let ι := A.val.toLinearMap
    obtain ⟨R, hR⟩ := ι.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have hmatrix : ContMDiff I Iₐ ∞ ((Units.val : (↥A)ˣ → ↥A) ∘ e.symm ∘ f) := by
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

end MatrixSubalgebras

private theorem mem_parabolic_iff_unit (m : J → ℤ) (g : G) :
    g ∈ P[m] ↔ g.val ∈ A[m] ∧ g.inv ∈ A[m] :=
  ⟨fun h ↦ ⟨h, (P[m]).inv_mem h⟩, And.left⟩

private theorem mem_levi_iff_unit (m : J → ℤ) (g : G) :
    g ∈ L[m] ↔ g.val ∈ D[m] ∧ g.inv ∈ D[m] :=
  ⟨fun h ↦ ⟨h, (L[m]).inv_mem h⟩, And.left⟩

/-- The atlas on the actual matrix parabolic transported from its units.

Blueprint: unitary_shimura.type_a_parabolic_lie_group
-/
@[instance_reducible]
def typeAParabolicChartedSpace (m : J → ℤ) : ChartedSpace ↥A[m] P[m] :=
  matrixSubalgebraUnitsChartedSpace A[m] P[m] (mem_parabolic_iff_unit m)

/-- The atlas on the actual matrix Levi subgroup transported from its units.

Blueprint: unitary_shimura.type_a_parabolic_lie_group
-/
@[instance_reducible]
def typeAParabolicLeviChartedSpace (m : J → ℤ) : ChartedSpace ↥D[m] L[m] :=
  matrixSubalgebraUnitsChartedSpace D[m] L[m] (mem_levi_iff_unit m)

local notation "Iₚ[" m "]" => 𝓘(ℝ, ↥A[m])
local notation "Iₗ[" m "]" => 𝓘(ℝ, ↥D[m])

/-- The matrix parabolic is a Lie group in the inherited topology.

Blueprint: unitary_shimura.type_a_parabolic_lie_group
-/
theorem lieGroup_typeAParabolic (m : J → ℤ) :
    let _ : ChartedSpace ↥A[m] P[m] := typeAParabolicChartedSpace m
    LieGroup Iₚ[m] ∞ P[m] :=
  lieGroup_matrixSubalgebraUnits A[m] P[m] (mem_parabolic_iff_unit m)

/-- The matrix Levi subgroup is a Lie group in the inherited topology.

Blueprint: unitary_shimura.type_a_parabolic_lie_group
-/
theorem lieGroup_typeAParabolicLevi (m : J → ℤ) :
    let _ : ChartedSpace ↥D[m] L[m] := typeAParabolicLeviChartedSpace m
    LieGroup Iₗ[m] ∞ L[m] :=
  lieGroup_matrixSubalgebraUnits D[m] L[m] (mem_levi_iff_unit m)

/-- The matrix inclusions of both subgroups are smooth.

Blueprint: unitary_shimura.type_a_parabolic_lie_group
-/
theorem contMDiff_typeAParabolic_typeAParabolicLevi_subtype (m : J → ℤ) :
    let _ : ChartedSpace ↥A[m] P[m] := typeAParabolicChartedSpace m
    let _ : ChartedSpace ↥D[m] L[m] := typeAParabolicLeviChartedSpace m
    ContMDiff Iₚ[m] Iₘ ∞ ((P[m]).subtype : P[m] → G) ∧
      ContMDiff Iₗ[m] Iₘ ∞ ((L[m]).subtype : L[m] → G) :=
  ⟨contMDiff_matrixSubalgebraUnits_subtype A[m] P[m] (mem_parabolic_iff_unit m),
    contMDiff_matrixSubalgebraUnits_subtype D[m] L[m] (mem_levi_iff_unit m)⟩

/-- Smoothness into the parabolic is equivalent to smoothness of the
underlying matrix.

Blueprint: unitary_shimura.type_a_parabolic_lie_group
-/
theorem contMDiff_into_typeAParabolic_iff
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    (m : J → ℤ) (f : X → P[m]) :
    let _ : ChartedSpace ↥A[m] P[m] := typeAParabolicChartedSpace m
    ContMDiff I Iₚ[m] ∞ f ↔ ContMDiff I Iₘ ∞ (fun x ↦ ((f x).val.val : Mat)) :=
  contMDiff_into_matrixSubalgebraUnits_iff A[m] P[m] (mem_parabolic_iff_unit m) f

section ParabolicLieAlgebra

local instance typeAParabolicModelComplete (m : J → ℤ) : CompleteSpace ↥A[m] :=
  FiniteDimensional.complete ℝ ↥A[m]

local instance typeAParabolicLieAlgebraRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

/-- The tangent algebra of the actual matrix parabolic is the
algebra of block triangular matrices, with its commutator bracket. -/
theorem exists_typeAParabolicLieAlgebraEquiv (m : J → ℤ) :
    let _ : ChartedSpace ↥A[m] P[m] := typeAParabolicChartedSpace m
    let _ : LieGroup Iₚ[m] ∞ P[m] := lieGroup_typeAParabolic m
    ∃ E : GroupLieAlgebra Iₚ[m] P[m] ≃ₗ⁅ℝ⁆ ↥A[m],
      ∀ X, (E X : Mat) =
        LieGroups.unitsLieAlgebraEquiv (A := Mat)
          (LieGroups.homLieDifferential (I := Iₚ[m]) (J := Iₘ) (P[m]).subtype X) := by
  intro _ _
  let A₀ := A[m]
  let e := matrixSubalgebraUnitsEquiv A₀ P[m] (mem_parabolic_iff_unit m)
  let _ : CompleteSpace ↥A₀ := FiniteDimensional.complete ℝ _
  have hi : ContMDiff Iₚ[m] Iₚ[m] ∞ (e.symm : P[m] → (↥A₀)ˣ) :=
    (localHomeomorphPullback_isLocalDiffeomorph (V := ↥A₀)
      (matrixSubalgebraUnitsHomeomorph A₀ P[m] (mem_parabolic_iff_unit m)).symm.isLocalHomeomorph).contMDiff
  have he : ContMDiff Iₚ[m] Iₚ[m] ∞ (e : (↥A₀)ˣ → P[m]) := by
    apply (contMDiff_into_typeAParabolic_iff m e).mpr
    exact A₀.val.toLinearMap.toContinuousLinearMap.contMDiff.comp Units.contMDiff_val
  let E : GroupLieAlgebra Iₚ[m] P[m] ≃ₗ⁅ℝ⁆ ↥A[m] :=
    (LieGroups.equivLieEquiv e.symm hi he).trans LieGroups.unitsLieAlgebraEquiv
  refine ⟨E,?_⟩
  intro X
  let u := Units.map A₀.val.toMonoidHom
  have hcomp : u.comp e.symm.toMonoidHom = (P[m]).subtype :=
    MonoidHom.ext fun g => congrArg Subtype.val (e.apply_symm_apply g)
  obtain ⟨hu,hdu⟩ := contMDiff_units_map_and_differential A₀.val
  have h := LieGroups.homLieDifferential_comp e.symm.toMonoidHom u hi hu
  rw [hcomp] at h
  rw [DFunLike.congr_fun h X]
  exact (hdu (LieGroups.homLieDifferential (I := Iₚ[m]) (J := Iₚ[m]) e.symm.toMonoidHom X)).symm

end ParabolicLieAlgebra

/-- Smoothness into the Levi subgroup is equivalent to smoothness of
the underlying matrix.

Blueprint: unitary_shimura.type_a_parabolic_lie_group
-/
theorem contMDiff_into_typeAParabolicLevi_iff
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    (m : J → ℤ) (f : X → L[m]) :
    let _ : ChartedSpace ↥D[m] L[m] := typeAParabolicLeviChartedSpace m
    ContMDiff I Iₗ[m] ∞ f ↔ ContMDiff I Iₘ ∞ (fun x ↦ ((f x).val.val : Mat)) :=
  contMDiff_into_matrixSubalgebraUnits_iff D[m] L[m] (mem_levi_iff_unit m) f

set_option backward.isDefEq.respectTransparency false in
/-- The Levi projection is smooth, because it acts by linear projection
on the ambient matrix.

Blueprint: unitary_shimura.type_a_parabolic_lie_group
-/
theorem contMDiff_typeAParabolicLeviRetraction (m : J → ℤ) :
    let _ : ChartedSpace ↥A[m] P[m] := typeAParabolicChartedSpace m
    let _ : ChartedSpace ↥D[m] L[m] := typeAParabolicLeviChartedSpace m
    ContMDiff Iₚ[m] Iₗ[m] ∞ (typeAParabolicLeviRetraction m : P[m] → L[m]) := by
  intro _ _
  let R : Mat →ₗ[ℝ] Mat :=
    { toFun := fun A i j ↦ if m i = m j then A i j else 0
      map_add' := fun A B ↦ Matrix.ext fun i j ↦ by
        by_cases h : m i = m j <;> simp [h]
      map_smul' := fun a A ↦ Matrix.ext fun i j ↦ by
        by_cases h : m i = m j <;> simp [h] }
  have h : ContMDiff Iₚ[m] Iₘ ∞ (fun g : P[m] ↦ (g.val.val : Mat)) :=
    Units.contMDiff_val.comp (contMDiff_typeAParabolic_typeAParabolicLevi_subtype m).1
  apply (contMDiff_into_typeAParabolicLevi_iff m (typeAParabolicLeviRetraction m)).mpr
  refine (R.toContinuousLinearMap.contMDiff.comp h).congr fun g ↦ ?_
  exact Matrix.ext fun i j ↦ typeAParabolicLeviRetraction_apply m g i j

open scoped SpecialOrthogonalCayley

local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "Iₖ" => 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))

set_option backward.isDefEq.respectTransparency false in
/-- The ordered parabolic and the full orthogonal subgroup admit the
smooth factors furnished by reverse Gram–Schmidt.

Blueprint: unitary_shimura.type_a_parabolic_lie_group
-/
theorem exists_typeASmoothParabolicOrthogonalFactors (o : J) {m : J → ℤ} (hm : Antitone m) :
    let _ : ChartedSpace ↥A[m] P[m] := typeAParabolicChartedSpace m
    let := typeAOrthogonalChartedSpace o
    ∃ (b : G → P[m]) (k : G → K), ContMDiff Iₘ Iₚ[m] ∞ b ∧
      ContMDiff Iₘ Iₖ ∞ k ∧ ∀ g, (b g : G) * (k g : G) = g := by
  intro _ _
  obtain ⟨b, q, hb, hq, h⟩ := exists_typeATriangularOrthogonalFactors (J := J)
  let p (g : G) : P[m] := ⟨b g, typeAUpperTriangular_le_parabolic hm (h g).1⟩
  let k (g : G) : K := ⟨q g, (h g).2.1⟩
  exact ⟨p, k, (contMDiff_into_typeAParabolic_iff m p).mpr (Units.contMDiff_val.comp hb),
    (contMDiff_into_typeAOrthogonalCayley_iff o k).mpr (Units.contMDiff_val.comp hq),
    fun g ↦ (h g).2.2⟩

end Langlands.RealCoveringGroups

import LieGroups.LinearLieAlgebra
import LieGroups.HomomorphismLieAlgebra
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Cofactor coordinates on the real special linear group -/

noncomputable section

open Matrix Set Topology
open scoped ContDiff Manifold Matrix.Norms.Operator Polynomial

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The principal cofactor associated with a distinguished diagonal entry. -/
def specialLinearPrincipalCofactor (j : J) (A : Matrix J J ℝ) : ℝ :=
  (A.updateRow j (Pi.single j 1)).det

theorem det_add_smul_diagonalSingle (j : J) (A : Matrix J J ℝ) (t : ℝ) :
    (A + t • Matrix.single j j 1).det = A.det + t * specialLinearPrincipalCofactor j A := by
  have he : A + t • Matrix.single j j 1 = A.updateRow j (A j + t • Pi.single j 1) := by
    ext p q
    by_cases hp : p = j
    · subst p
      by_cases hq : q = j
      · subst q
        simp
      · simp [hq, Ne.symm hq]
    · simp [hp, Ne.symm hp, Matrix.updateRow_ne]
  rw [he, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
  rfl

@[simp] theorem specialLinearPrincipalCofactor_one (j : J) :
    specialLinearPrincipalCofactor j (1 : Matrix J J ℝ) = 1 := by
  have hj : ((1 : Matrix J J ℝ) j) = Pi.single j 1 := by
    funext q
    by_cases he : q = j
    · subst q
      simp
    · simp [he, Ne.symm he]
  simp only [specialLinearPrincipalCofactor, ← hj, Matrix.updateRow_eq_self, Matrix.det_one]

theorem specialLinearPrincipalCofactor_add_smul_diagonalSingle
    (j : J) (A : Matrix J J ℝ) (t : ℝ) :
    specialLinearPrincipalCofactor j (A + t • Matrix.single j j 1) =
      specialLinearPrincipalCofactor j A := by
  unfold specialLinearPrincipalCofactor
  congr 1
  ext p q
  by_cases hp : p = j
  · subst p
    simp
  · simp [Matrix.updateRow_ne, hp, Ne.symm hp]

/-- Projection along the elementary matrix for the distinguished entry. -/
def specialLinearOmitDiagonal (j : J) (A : Matrix J J ℝ) : Matrix J J ℝ :=
  A + (-A j j) • Matrix.single j j 1

/-- The inverse rational formula on the open set where the cofactor is nonzero. -/
def specialLinearRestoreDiagonal (j : J) (B : Matrix J J ℝ) : Matrix J J ℝ :=
  B + ((1 - B.det) / specialLinearPrincipalCofactor j B) • Matrix.single j j 1

omit [Fintype J] in
@[simp] theorem specialLinearOmitDiagonal_entry (j : J) (A : Matrix J J ℝ) :
    specialLinearOmitDiagonal j A j j = 0 := by
  simp [specialLinearOmitDiagonal]

theorem det_specialLinearRestoreDiagonal (j : J) (B : Matrix J J ℝ)
    (hc : specialLinearPrincipalCofactor j B ≠ 0) :
    (specialLinearRestoreDiagonal j B).det = 1 := by
  rw [specialLinearRestoreDiagonal, det_add_smul_diagonalSingle, div_mul_cancel₀ _ hc]
  ring

theorem specialLinearRestoreDiagonal_omit (j : J) (A : Matrix J J ℝ)
    (hA : A.det = 1) (hc : specialLinearPrincipalCofactor j A ≠ 0) :
    specialLinearRestoreDiagonal j (specialLinearOmitDiagonal j A) = A := by
  unfold specialLinearRestoreDiagonal specialLinearOmitDiagonal
  rw [specialLinearPrincipalCofactor_add_smul_diagonalSingle, det_add_smul_diagonalSingle, hA]
  have he : (1 - (1 + -A j j * specialLinearPrincipalCofactor j A)) /
      specialLinearPrincipalCofactor j A = A j j := by
    apply (div_eq_iff hc).mpr
    ring
  rw [he, neg_smul, add_assoc, neg_add_cancel, add_zero]

theorem specialLinearOmitDiagonal_restore (j : J) (B : Matrix J J ℝ)
    (hB : B j j = 0) :
    specialLinearOmitDiagonal j (specialLinearRestoreDiagonal j B) = B := by
  simp [specialLinearOmitDiagonal, specialLinearRestoreDiagonal, hB, add_assoc]

local notation "M" => Matrix J J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ

/-- The coordinate space obtained by omitting one diagonal entry.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
def specialLinearCofactorSpace (j : J) : Submodule ℝ M :=
  LinearMap.ker (Matrix.entryLinearMap ℝ ℝ j j)

local notation "S" => specialLinearCofactorSpace

namespace SpecialLinearCofactor

scoped instance (priority := 2000) matrixTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

scoped instance (priority := 2000) coordinateTopology (j : J) : TopologicalSpace ↥(S j) :=
  let n : NormedAddCommGroup ↥(S j) := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

end SpecialLinearCofactor

open scoped SpecialLinearCofactor

private theorem continuous_slCofactor (j : J) : Continuous (specialLinearPrincipalCofactor j) := by
  exact (continuous_id.matrix_updateRow j continuous_const).matrix_det

private theorem continuous_slOmitDiagonal (j : J) : Continuous (specialLinearOmitDiagonal j) := by
  have h : Continuous (fun A : M ↦ A j j) := continuous_id.matrix_elem j j
  exact continuous_id.add (h.neg.smul continuous_const)

/-- The cofactor chart has source where the specified principal cofactor is nonzero. -/
def specialLinearCofactorSource (j : J) : Set SL :=
  {g | specialLinearPrincipalCofactor j g.val ≠ 0}

/-- The same nonvanishing condition describes the image of the chart. -/
def specialLinearCofactorTarget (j : J) : Set (S j) :=
  {B | specialLinearPrincipalCofactor j (B : M) ≠ 0}

private theorem isOpen_slCofactorSource (j : J) : IsOpen (specialLinearCofactorSource j) :=
  isOpen_ne_fun ((continuous_slCofactor j).comp continuous_induced_dom) continuous_const

private theorem isOpen_slCofactorTarget (j : J) : IsOpen (specialLinearCofactorTarget j) :=
  isOpen_ne_fun ((continuous_slCofactor j).comp continuous_subtype_val) continuous_const

private theorem one_mem_slCofactorSource (j : J) : (1 : SL) ∈ specialLinearCofactorSource j := by
  change specialLinearPrincipalCofactor j (1 : M) ≠ 0
  simp

private def slCofactorCoordinate (j : J) (a : specialLinearCofactorSource j) :
    specialLinearCofactorTarget j :=
  ⟨⟨specialLinearOmitDiagonal j a.val.val, specialLinearOmitDiagonal_entry j a.val.val⟩,
    by
      change specialLinearPrincipalCofactor j (specialLinearOmitDiagonal j a.val.val) ≠ 0
      rw [specialLinearOmitDiagonal, specialLinearPrincipalCofactor_add_smul_diagonalSingle]
      exact a.property⟩

private def slCofactorInverse (j : J) (B : specialLinearCofactorTarget j) :
    specialLinearCofactorSource j :=
  ⟨⟨specialLinearRestoreDiagonal j (B.val : M),
      det_specialLinearRestoreDiagonal j (B.val : M) B.property⟩, by
    change specialLinearPrincipalCofactor j (specialLinearRestoreDiagonal j (B.val : M)) ≠ 0
    rw [specialLinearRestoreDiagonal, specialLinearPrincipalCofactor_add_smul_diagonalSingle]
    exact B.property⟩

private def slCofactorHomeomorph (j : J) :
    specialLinearCofactorSource j ≃ₜ specialLinearCofactorTarget j where
  toFun := slCofactorCoordinate j
  invFun := slCofactorInverse j
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    exact specialLinearRestoreDiagonal_omit j a.val.val a.val.property a.property
  right_inv B := by
    apply Subtype.ext
    apply Subtype.ext
    exact specialLinearOmitDiagonal_restore j (B.val : M) B.val.property
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    exact (continuous_slOmitDiagonal j).comp
      (continuous_induced_dom.comp continuous_subtype_val)
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    have hB : Continuous (fun B : specialLinearCofactorTarget j ↦ (B.val : M)) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact hB.add (((continuous_const.sub hB.matrix_det).div
      ((continuous_slCofactor j).comp hB) (fun B ↦ B.property)).smul continuous_const)

local instance cofactorSourceNonempty (j : J) : Nonempty (specialLinearCofactorSource j) :=
  ⟨⟨1, one_mem_slCofactorSource j⟩⟩

local instance cofactorTargetNonempty (j : J) : Nonempty (specialLinearCofactorTarget j) :=
  ⟨slCofactorCoordinate j ⟨1, one_mem_slCofactorSource j⟩⟩

/-- An open chart on the actual matrix group is obtained by omitting one diagonal entry.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
def specialLinearCofactorChart (j : J) : OpenPartialHomeomorph SL (S j) :=
  (((isOpen_slCofactorSource j).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    Subtype.val).symm.transHomeomorph (slCofactorHomeomorph j)).trans
    ((isOpen_slCofactorTarget j).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)

/-- The source consists of matrices with nonvanishing distinguished cofactor.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
theorem specialLinearCofactorChart_source (j : J) :
    (specialLinearCofactorChart j).source = specialLinearCofactorSource j := by
  simp [specialLinearCofactorChart]

/-- The target is the corresponding cofactor-nonvanishing set of the coordinate space.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
theorem specialLinearCofactorChart_target (j : J) :
    (specialLinearCofactorChart j).target = specialLinearCofactorTarget j := by
  simp [specialLinearCofactorChart]

/-- The chart omits the distinguished diagonal entry.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
theorem specialLinearCofactorChart_apply (j : J) (a : SL) (ha : a ∈ specialLinearCofactorSource j) :
    ((specialLinearCofactorChart j a : S j) : M) = specialLinearOmitDiagonal j a.val := by
  let H := (isOpen_slCofactorSource j).isOpenEmbedding_subtypeVal
  have he := H.toOpenPartialHomeomorph_left_inv (f := Subtype.val) (x := ⟨a, ha⟩)
  change (((slCofactorHomeomorph j ((H.toOpenPartialHomeomorph Subtype.val).symm a)).val : S j) : M) = _
  rw [he]
  rfl

/-- The inverse chart restores the distinguished diagonal entry.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
theorem specialLinearCofactorChart_symm_apply (j : J) (B : S j)
    (hB : B ∈ specialLinearCofactorTarget j) :
    ((specialLinearCofactorChart j).symm B).val = specialLinearRestoreDiagonal j (B : M) := by
  let H := (isOpen_slCofactorTarget j).isOpenEmbedding_subtypeVal
  have he := H.toOpenPartialHomeomorph_left_inv (f := Subtype.val) (x := ⟨B, hB⟩)
  change ((slCofactorHomeomorph j).symm ((H.toOpenPartialHomeomorph Subtype.val).symm B)).val.val = _
  rw [he]
  rfl

private def translatedCofactorChart (j : J) (g : SL) : OpenPartialHomeomorph SL (S j) :=
  (Homeomorph.mulLeft g⁻¹).transOpenPartialHomeomorph (specialLinearCofactorChart j)

private theorem translatedCofactorChart_source (j : J) (g : SL) :
    (translatedCofactorChart j g).source = {a : SL | g⁻¹ * a ∈ specialLinearCofactorSource j} := by
  simp [translatedCofactorChart, specialLinearCofactorChart_source]
  rfl

private theorem translatedCofactorChart_target (j : J) (g : SL) :
    (translatedCofactorChart j g).target = specialLinearCofactorTarget j := by
  simp [translatedCofactorChart, specialLinearCofactorChart_target]

private theorem translatedCofactorChart_apply (j : J) (g a : SL)
    (ha : a ∈ (translatedCofactorChart j g).source) :
    ((translatedCofactorChart j g a : S j) : M) = specialLinearOmitDiagonal j (g⁻¹ * a).val := by
  rw [translatedCofactorChart_source] at ha
  exact specialLinearCofactorChart_apply j (g⁻¹ * a) ha

private theorem translatedCofactorChart_symm_apply (j : J) (g : SL) (B : S j)
    (hB : B ∈ (translatedCofactorChart j g).target) :
    ((translatedCofactorChart j g).symm B).val = g.val * specialLinearRestoreDiagonal j (B : M) := by
  rw [translatedCofactorChart_target] at hB
  change ((Homeomorph.mulLeft g⁻¹).symm ((specialLinearCofactorChart j).symm B)).val = _
  rw [Homeomorph.mulLeft_symm, inv_inv]
  change g.val * ((specialLinearCofactorChart j).symm B).val = _
  rw [specialLinearCofactorChart_symm_apply j B hB]

/-- The left translates of the cofactor chart cover the entire special linear group.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
@[instance_reducible]
def specialLinearCofactorChartedSpace (j : J) : ChartedSpace ↥(S j) SL where
  atlas := Set.range (translatedCofactorChart j)
  chartAt := translatedCofactorChart j
  mem_chart_source g := by
    rw [translatedCofactorChart_source]
    change g⁻¹ * g ∈ specialLinearCofactorSource j
    rw [inv_mul_cancel]
    exact one_mem_slCofactorSource j
  chart_mem_atlas g := Set.mem_range_self g

private def cofactorProjection (j : J) : M →L[ℝ] S j :=
  (((LinearMap.id : M →ₗ[ℝ] M) -
    (Matrix.entryLinearMap ℝ ℝ j j).smulRight (Matrix.single j j (1 : ℝ))).codRestrict
      (S j) (fun A ↦ by
        change (A - A j j • Matrix.single j j (1 : ℝ)) j j = 0
        simp)).toContinuousLinearMap

private theorem cofactorProjection_apply (j : J) (A : M) :
    (cofactorProjection j A : M) = specialLinearOmitDiagonal j A := by
  change A - A j j • Matrix.single j j (1 : ℝ) = _
  rw [specialLinearOmitDiagonal, neg_smul, sub_eq_add_neg]

private theorem contDiff_matrixDet_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → M} (h : ∀ i j, ContDiff ℝ ∞ (fun x ↦ A x i j)) :
    ContDiff ℝ ∞ (fun x ↦ (A x).det) := by
  simp_rw [Matrix.det_apply']
  apply ContDiff.sum
  intro p hp
  exact contDiff_const.mul (contDiff_prod fun i _ ↦ h (p i) i)

private theorem contDiff_slEntry (i j : J) : ContDiff ℝ ∞ (fun A : M ↦ A i j) :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff

private theorem contDiff_slCofactor (j : J) : ContDiff ℝ ∞ (specialLinearPrincipalCofactor j) := by
  apply contDiff_matrixDet_of_entries
  intro i k
  by_cases hi : i = j
  · subst i
    simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : M ↦ (Pi.single j 1 : J → ℝ) k))
  · simpa only [Matrix.updateRow_ne hi] using contDiff_slEntry i k

private theorem contDiffAt_slRestoreDiagonal (j : J) (B : M)
    (hB : specialLinearPrincipalCofactor j B ≠ 0) :
    ContDiffAt ℝ ∞ (specialLinearRestoreDiagonal j) B := by
  have hd : ContDiff ℝ ∞ (Matrix.det : M → ℝ) :=
    contDiff_matrixDet_of_entries contDiff_slEntry
  exact contDiffAt_id.add (((contDiff_const.sub hd).contDiffAt.div
    (contDiff_slCofactor j).contDiffAt hB).smul contDiffAt_const)

private theorem contDiffOn_cofactorInverse (j : J) :
    ContDiffOn ℝ ∞ (fun B : S j ↦ specialLinearRestoreDiagonal j (B : M))
      (specialLinearCofactorTarget j) := by
  intro B hB
  exact ((contDiffAt_slRestoreDiagonal j (B : M) hB).comp B (S j).subtypeL.contDiff.contDiffAt).contDiffWithinAt

local instance cofactorChartedSpace (j : J) : ChartedSpace ↥(S j) SL :=
  specialLinearCofactorChartedSpace j

/-- The cofactor coordinates define a smooth manifold on the determinant-one matrix group.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
theorem specialLinearCofactorIsManifold (j : J) : IsManifold 𝓘(ℝ, ↥(S j)) ∞ SL := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨g, rfl⟩ ⟨h, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id_eq, range_id, inter_univ]
  let F (B : S j) : M := h⁻¹.val * (g.val * specialLinearRestoreDiagonal j (B : M))
  have hF : ContDiffOn ℝ ∞ F ((translatedCofactorChart j g).symm ≫ₕ translatedCofactorChart j h).source := by
    refine (contDiffOn_const.mul (contDiffOn_const.mul (contDiffOn_cofactorInverse j))).mono ?_
    intro B hB
    have hm : B ∈ (translatedCofactorChart j g).target := hB.1
    rwa [translatedCofactorChart_target] at hm
  refine ((cofactorProjection j).contDiff.comp_contDiffOn hF).congr ?_
  intro B hB
  apply Subtype.ext
  have hm : (translatedCofactorChart j g).symm B ∈ (translatedCofactorChart j h).source := hB.2
  have ht : B ∈ (translatedCofactorChart j g).target := hB.1
  change ((translatedCofactorChart j h ((translatedCofactorChart j g).symm B) : S j) : M) =
    (cofactorProjection j (F B) : M)
  rw [translatedCofactorChart_apply j h _ hm, cofactorProjection_apply]
  change specialLinearOmitDiagonal j (h⁻¹.val * ((translatedCofactorChart j g).symm B).val) = _
  rw [translatedCofactorChart_symm_apply j g B ht]

attribute [local instance] specialLinearCofactorIsManifold

local notation "Iₛ" j => 𝓘(ℝ, ↥(S j))
local notation "Iₘ" => 𝓘(ℝ, M)

local instance cofactorAmbientChartedSpace : ChartedSpace M M := chartedSpaceSelf M

local instance cofactorAmbientMul : ContMDiffMul Iₘ ∞ M where
  contMDiff_mul := by
    rw [← modelWithCornersSelf_prod (𝕜 := ℝ) (E := M) (F := M), chartedSpaceSelf_prod]
    exact (contDiff_fst.mul contDiff_snd).contMDiff

local instance cofactorAmbientAdd : ContMDiffAdd Iₘ ∞ M :=
  instContMDiffAddSelf (𝕜 := ℝ) (E := M) (n := ∞)

/-- The matrix inclusion is smooth in the cofactor atlas.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
theorem contMDiff_specialLinearCofactor_val (j : J) :
    ContMDiff (Iₛ j) Iₘ ∞ (fun g : SL ↦ g.val) := by
  apply contMDiff_of_locally_contMDiffOn
  intro g
  let e := translatedCofactorChart j g
  refine ⟨e.source, e.open_source, mem_chart_source (S j) g, ?_⟩
  let F (B : S j) : M := g.val * specialLinearRestoreDiagonal j (B : M)
  have hF : ContMDiffOn (Iₛ j) Iₘ ∞ F e.target := by
    rw [show e.target = specialLinearCofactorTarget j from translatedCofactorChart_target j g]
    exact (contDiffOn_const.mul (contDiffOn_cofactorInverse j)).contMDiffOn
  have he : ContMDiffOn (Iₛ j) (Iₛ j) ∞ e e.source := contMDiffOn_chart (x := g)
  apply (hF.comp he e.mapsTo).congr
  intro a ha
  change a.val = g.val * specialLinearRestoreDiagonal j ((e a : S j) : M)
  rw [← translatedCofactorChart_symm_apply j g (e a) (e.mapsTo ha)]
  change a.val = (e.symm (e a)).val
  rw [e.left_inv ha]

/-- Every matrix coefficient of the real special linear group is smooth.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
theorem contMDiff_specialLinearCofactor_entry (j i k : J) :
    ContMDiff (Iₛ j) 𝓘(ℝ, ℝ) ∞ (fun g : SL ↦ g.val i k) :=
  (contDiff_slEntry i k).contMDiff.comp (contMDiff_specialLinearCofactor_val j)

/-- Smoothness of the matrix-valued composite implies smoothness into the cofactor atlas.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
theorem contMDiff_into_specialLinearCofactor (j : J) {E H N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] (f : N → SL)
    (hf : ContMDiff I Iₘ ∞ (fun x ↦ (f x).val)) : ContMDiff I (Iₛ j) ∞ f := by
  intro x
  let e := translatedCofactorChart j (f x)
  have hx : f x ∈ e.source := mem_chart_source (S j) (f x)
  have hc : Continuous f := continuous_induced_rng.mpr hf.continuous
  apply (contMDiffAt_iff_target_of_mem_source (I := I) (I' := Iₛ j) (n := ∞)
    (f := f) (y := f x) hx).mpr
  refine ⟨hc.continuousAt, ?_⟩
  rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  let F (y : N) : M := ((f x)⁻¹).val * (f y).val
  have hF : ContMDiff I Iₘ ∞ F := contMDiff_const.mul hf
  have hsm : ContMDiff I (Iₛ j) ∞ (fun y ↦ cofactorProjection j (F y)) :=
    (cofactorProjection j).contDiff.contMDiff.comp hF
  apply hsm.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [(e.open_source.preimage hc).mem_nhds hx] with y hy
  change e (f y) = cofactorProjection j (F y)
  apply Subtype.ext
  rw [cofactorProjection_apply]
  exact translatedCofactorChart_apply j (f x) (f y) hy

/-- A map to the cofactor atlas is smooth if all its matrix coefficients are smooth.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
theorem contMDiff_into_specialLinearCofactor_of_entries (j : J) {E H N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] (f : N → SL)
    (hf : ∀ i k, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ (f x).val i k)) : ContMDiff I (Iₛ j) ∞ f := by
  apply contMDiff_into_specialLinearCofactor j f
  have hs (i k : J) : ContMDiff I Iₘ ∞ (fun x ↦ Matrix.single i k ((f x).val i k)) := by
    let L : ℝ →L[ℝ] M := (Matrix.singleLinearMap ℝ i k).toContinuousLinearMap
    exact L.contDiff.contMDiff.comp (hf i k)
  refine (contMDiff_finsetSum (t := Finset.univ) fun i _ ↦
    contMDiff_finsetSum (t := Finset.univ) fun k _ ↦ hs i k).congr ?_
  exact fun x ↦ Matrix.matrix_eq_sum_single ((f x).val)

private theorem contDiffAt_slMatrixInverse (A : M) (hA : A.det ≠ 0) :
    ContDiffAt ℝ ∞ (fun B : M ↦ B⁻¹) A := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA)
  simpa only [Matrix.nonsing_inv_eq_ringInverse, hu] using (contDiffAt_ringInverse ℝ (n := ∞) u)

/-- The real special linear group is a Lie group in the cofactor atlas.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
theorem specialLinearCofactorLieGroup (j : J) : LieGroup (Iₛ j) ∞ SL where
  contMDiff_mul := by
    apply contMDiff_into_specialLinearCofactor j (fun p : SL × SL ↦ p.1 * p.2)
    exact ((contMDiff_specialLinearCofactor_val j).comp contMDiff_fst).mul
      ((contMDiff_specialLinearCofactor_val j).comp contMDiff_snd)
  contMDiff_inv := by
    apply contMDiff_into_specialLinearCofactor j (fun g : SL ↦ g⁻¹)
    have hi : (fun g : SL ↦ (g⁻¹).val) = (fun g : SL ↦ g.val⁻¹) := by
      funext g
      simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.inv_def, g.property]
    rw [hi]
    intro g
    exact (contDiffAt_slMatrixInverse g.val (g.property.symm ▸ one_ne_zero)).contMDiffAt.comp g
      (contMDiff_specialLinearCofactor_val j).contMDiffAt

private theorem hasDerivAt_det_one_add_smul (X : M) :
    HasDerivAt (fun t : ℝ ↦ ((1 : M) + t • X).det) X.trace 0 := by
  let p := ((1 : Matrix J J ℝ[X]) + (Polynomial.X : ℝ[X]) • X.map Polynomial.C).det
  have he (t : ℝ) : p.eval t = ((1 : M) + t • X).det := by
    change (Polynomial.evalRingHom t) ((1 + (Polynomial.X : ℝ[X]) • X.map Polynomial.C).det) = _
    rw [RingHom.map_det]
    congr 1
    ext i k
    simp [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp [mul_comm]
  have h := p.hasDerivAt 0
  rw [funext he, show p.derivative.eval 0 = X.trace from Matrix.derivative_det_one_add_X_smul X] at h
  exact h

private theorem hasFDerivAt_det_one_from_smooth
    (h : ContDiff ℝ ∞ (Matrix.det : M → ℝ)) :
    HasFDerivAt (Matrix.det : M → ℝ)
      (Matrix.traceLinearMap J ℝ ℝ).toContinuousLinearMap (1 : M) := by
  have hd := (h.differentiable (by simp) (1 : M)).hasFDerivAt
  refine hd.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro X
  have hl : HasDerivAt (fun t : ℝ ↦ (1 : M) + t • X) X 0 := by
    let m : ℝ →L[ℝ] M := (ContinuousLinearMap.id ℝ ℝ).smulRight X
    have hm : HasDerivAt m (m 1) 0 := m.hasFDerivAt.hasDerivAt
    simpa only [m, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
      using hm.const_add (1 : M)
  have hc := hd.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact hc.unique (hasDerivAt_det_one_add_smul X)

private def traceCLM : M →L[ℝ] ℝ :=
  (Matrix.traceLinearMap J ℝ ℝ).toContinuousLinearMap

private def traceZeroLift (j : J) : S j →L[ℝ] M :=
  (S j).subtypeL - (traceCLM.comp (S j).subtypeL).smulRight (Matrix.single j j 1)

private theorem hasFDerivAt_restoreDiagonal (j : J) (B₀ : S j)
    (h₀ : B₀ ∈ specialLinearCofactorTarget j)
    (hR₀ : specialLinearRestoreDiagonal j (B₀ : M) = 1)
    (hdet : HasFDerivAt (Matrix.det : M → ℝ) traceCLM (1 : M)) :
    HasFDerivAt (fun B : S j ↦ specialLinearRestoreDiagonal j (B : M))
      (traceZeroLift j) B₀ := by
  let R (B : S j) : M := specialLinearRestoreDiagonal j (B : M)
  have hD := (((contDiffAt_slRestoreDiagonal j (B₀ : M) h₀).comp B₀
    (S j).subtypeL.contDiff.contDiffAt).differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt R (fderiv ℝ R B₀) B₀ at hD
  let D := fderiv ℝ R B₀
  have hRD : HasFDerivAt R D B₀ := hD
  have hd' : HasFDerivAt (Matrix.det : M → ℝ) traceCLM (R B₀) := by
    rw [show R B₀ = 1 from hR₀]
    exact hdet
  have ht : HasFDerivAt (fun B ↦ (R B).det) (traceCLM.comp D) B₀ :=
    hd'.comp B₀ hRD
  have hel : (fun _ : S j ↦ (1 : ℝ)) =ᶠ[𝓝 B₀] fun B ↦ (R B).det := by
    filter_upwards [(isOpen_slCofactorTarget j).mem_nhds h₀] with B hB
    exact (det_specialLinearRestoreDiagonal j (B : M) hB).symm
  have hz : traceCLM.comp D = 0 :=
    (ht.congr_of_eventuallyEq hel).unique (hasFDerivAt_const (1 : ℝ) B₀)
  have hp : (fun B ↦ cofactorProjection j (R B)) = id := by
    funext B
    apply Subtype.ext
    rw [cofactorProjection_apply]
    exact specialLinearOmitDiagonal_restore j (B : M) B.property
  have hPD := (cofactorProjection j).hasFDerivAt.comp B₀ hRD
  change HasFDerivAt (fun B ↦ cofactorProjection j (R B)) ((cofactorProjection j).comp D) B₀ at hPD
  rw [hp] at hPD
  have hproj : (cofactorProjection j).comp D = ContinuousLinearMap.id ℝ (S j) :=
    hPD.unique (hasFDerivAt_id B₀)
  refine hRD.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro X
  have hd : (D X).trace = 0 := DFunLike.congr_fun hz X
  have hv : ((cofactorProjection j (D X) : S j) : M) = X :=
    congrArg Subtype.val (DFunLike.congr_fun hproj X)
  rw [cofactorProjection_apply] at hv
  have htr := congrArg Matrix.trace hv
  rw [specialLinearOmitDiagonal, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_single_eq_same, hd, zero_add, smul_eq_mul, mul_one] at htr
  change D X = (X : M) - (X : M).trace • Matrix.single j j 1
  apply eq_sub_of_add_eq
  rw [← htr]
  exact hv

private theorem mfderiv_specialLinearCofactor_val_one (j : J) :
    mfderiv (Iₛ j) Iₘ (fun g : SL ↦ g.val) (1 : SL) = traceZeroLift j := by
  have hdet : HasFDerivAt (Matrix.det : M → ℝ) traceCLM (1 : M) :=
    hasFDerivAt_det_one_from_smooth (contDiff_matrixDet_of_entries contDiff_slEntry)
  let f := fun g : SL ↦ g.val
  let e := translatedCofactorChart j (1 : SL)
  let B₀ := e (1 : SL)
  have hb : (1 : SL) ∈ e.source := mem_chart_source (S j) _
  have ht : B₀ ∈ e.target := e.mapsTo hb
  have h₀ : B₀ ∈ specialLinearCofactorTarget j := by
    rwa [translatedCofactorChart_target] at ht
  have hR₀ : specialLinearRestoreDiagonal j (B₀ : M) = 1 := by
    have he := translatedCofactorChart_symm_apply j (1 : SL) B₀ ht
    change (e.symm B₀).val = (1 : M) * specialLinearRestoreDiagonal j (B₀ : M) at he
    rw [one_mul] at he
    exact he.symm.trans (congrArg (fun g : SL ↦ g.val) (e.left_inv hb))
  have h := hasFDerivAt_restoreDiagonal j B₀ h₀ hR₀ hdet
  have heq : writtenInExtChartAt (Iₛ j) Iₘ (1 : SL) f =ᶠ[𝓝 B₀]
      fun B : S j ↦ specialLinearRestoreDiagonal j (B : M) := by
    filter_upwards [e.open_target.mem_nhds ht] with B hB
    change (e.symm B).val = _
    have hval := translatedCofactorChart_symm_apply j (1 : SL) B hB
    change _ = (1 : M) * _ at hval
    exact hval.trans (one_mul _)
  have hd : MDifferentiableAt (Iₛ j) Iₘ f (1 : SL) :=
    (contMDiff_specialLinearCofactor_val j).mdifferentiableAt (by simp)
  have hmf : mfderiv (Iₛ j) Iₘ f (1 : SL) =
      fderivWithin ℝ (writtenInExtChartAt (Iₛ j) Iₘ (1 : SL) f) (range (Iₛ j)) B₀ := if_pos hd
  rw [hmf, show range (Iₛ j) = univ from range_id, fderivWithin_univ]
  exact (h.congr_of_eventuallyEq heq).fderiv

/-- The identity differential restores the trace-zero condition in the omitted entry.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
theorem mfderiv_specialLinearCofactor_val_one_apply (j : J) (X : S j) :
    mfderiv (Iₛ j) Iₘ (fun g : SL ↦ g.val) (1 : SL) X =
      (X : M) - (X : M).trace • Matrix.single j j 1 := by
  rw [mfderiv_specialLinearCofactor_val_one]
  rfl

attribute [local instance] specialLinearCofactorLieGroup

local instance cofactorMatrixRegularity (j : J) : LieGroup (Iₛ j) (minSmoothness ℝ 3) SL :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

private theorem trace_traceZeroLift (j : J) (X : S j) : (traceZeroLift j X).trace = 0 := by
  change ((X : M) - (X : M).trace • Matrix.single j j 1).trace = 0
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_single_eq_same, smul_eq_mul, mul_one, sub_self]

private theorem cofactorProjection_traceZeroLift (j : J) (X : S j) :
    cofactorProjection j (traceZeroLift j X) = X := by
  apply Subtype.ext
  rw [cofactorProjection_apply]
  have hX : (X : M) j j = 0 := X.property
  change specialLinearOmitDiagonal j ((X : M) - (X : M).trace • Matrix.single j j 1) = X
  simp [specialLinearOmitDiagonal, Matrix.sub_apply, hX]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The differential of matrix inclusion identifies the actual
special linear tangent Lie algebra with the trace-zero matrix Lie algebra.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
theorem exists_specialLinearCofactorLieEquiv_sl (j : J) :
    ∃ D : GroupLieAlgebra (Iₛ j) SL ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl J ℝ,
      ∀ X : GroupLieAlgebra (Iₛ j) SL, (D X : M) =
        ((show S j from X) : M) - ((show S j from X) : M).trace • Matrix.single j j 1 := by
  let : CompleteSpace M := FiniteDimensional.complete ℝ _
  let : CompleteSpace ↥(S j) := FiniteDimensional.complete ℝ _
  let q : SL →* Mˣ := Matrix.SpecialLinearGroup.toGL
  have hq : ContMDiff (Iₛ j) Iₘ ∞ q := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact contMDiff_specialLinearCofactor_val j
  let D : GroupLieAlgebra (Iₛ j) SL →ₗ⁅ℝ⁆ M :=
    LieGroups.unitsLieAlgebraEquiv.toLieHom.comp (LieGroups.homLieHom q hq)
  have hD (X : GroupLieAlgebra (Iₛ j) SL) : D X = traceZeroLift j (show S j from X) := by
    have hv : MDifferentiableAt Iₘ Iₘ (Units.val : Mˣ → M) (1 : Mˣ) :=
      (Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).mdifferentiableAt (by simp)
    have hc := mfderiv_comp (I := Iₛ j) (I' := Iₘ) (I'' := Iₘ) (1 : SL)
      (show MDifferentiableAt Iₘ Iₘ (Units.val : Mˣ → M) (q 1) by rw [q.map_one]; exact hv)
      (hq.mdifferentiableAt (by simp))
    change mfderiv (Iₛ j) Iₘ (fun g : SL ↦ g.val) (1 : SL) =
      (mfderiv Iₘ Iₘ (Units.val : Mˣ → M) (q 1)).comp (mfderiv (Iₛ j) Iₘ q (1 : SL)) at hc
    rw [mfderiv_specialLinearCofactor_val_one, q.map_one] at hc
    calc
      D X = mfderiv Iₘ Iₘ (Units.val : Mˣ → M) (1 : Mˣ)
          (mfderiv (Iₛ j) Iₘ q (1 : SL) X) :=
        DFunLike.congr_fun (LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val (A := M))
          (LieGroups.homLieDifferential (I := Iₛ j) (J := Iₘ) q X)
      _ = traceZeroLift j (show S j from X) := (DFunLike.congr_fun hc X).symm
  let L := LieAlgebra.SpecialLinear.sl J ℝ
  let F : GroupLieAlgebra (Iₛ j) SL →ₗ⁅ℝ⁆ L :=
    { D.toLinearMap.codRestrict L.toSubmodule (fun X ↦ by
        change (D X).trace = 0
        rw [hD]
        exact trace_traceZeroLift j _) with
      map_lie' := fun {X Y} ↦ Subtype.ext (D.map_lie X Y) }
  have hF (X : GroupLieAlgebra (Iₛ j) SL) : (F X : M) = traceZeroLift j (show S j from X) := hD X
  have hbij : Function.Bijective F := by
    constructor
    · intro X Y h
      have he := congrArg (fun v : L ↦ cofactorProjection j (v : M)) h
      simp only [hF, cofactorProjection_traceZeroLift] at he
      exact he
    · intro Y
      refine ⟨(cofactorProjection j (Y : M) : S j), ?_⟩
      apply Subtype.ext
      rw [hF]
      change ((cofactorProjection j (Y : M) : S j) : M) -
        ((cofactorProjection j (Y : M) : S j) : M).trace • Matrix.single j j 1 = _
      rw [cofactorProjection_apply]
      have ht : (Y : M).trace = 0 := Y.property
      simp only [specialLinearOmitDiagonal, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_single_eq_same, ht, zero_add, smul_eq_mul, mul_one]
      exact add_sub_cancel_right (Y : M) _
  exact ⟨LieEquiv.ofBijective F hbij, fun X ↦ hD X⟩

namespace SpecialLinearCofactor

scoped instance chartedSpace (j : J) : ChartedSpace ↥(S j) SL :=
  specialLinearCofactorChartedSpace j

scoped instance lieGroup (j : J) : LieGroup (Iₛ j) ∞ SL :=
  specialLinearCofactorLieGroup j

end SpecialLinearCofactor

end Langlands.RealCoveringGroups

import LieGroups.LinearLieAlgebra
import LieGroups.HomomorphismLieAlgebra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalConnected
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Cayley coordinates for the real special orthogonal group -/

noncomputable section

open Matrix Set Topology
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℝ
local notation "K" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)

namespace SpecialOrthogonalCayley

scoped instance (priority := 2000) matrixTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

scoped instance (priority := 2000) skewTopology : TopologicalSpace ↥S :=
  let n : NormedAddCommGroup ↥S := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

end SpecialOrthogonalCayley

open scoped SpecialOrthogonalCayley

/-- The domain of the Cayley coordinates on the original compact group.

Blueprint: unitary_shimura.special_orthogonal_cayley_chart
-/
def specialOrthogonalCayleyDomain : Set ↥K :=
  {g | ((g : M) + 1).det ≠ 0}

private theorem isOpen_cayleyDomain : IsOpen (specialOrthogonalCayleyDomain (J := J)) :=
  isOpen_ne_fun (continuous_subtype_val.add continuous_const).matrix_det continuous_const

private theorem det_two_identity_ne_zero : ((2 : ℝ) • (1 : M)).det ≠ 0 := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  positivity

/-- The identity belongs to the domain of the Cayley coordinates.

Blueprint: unitary_shimura.special_orthogonal_cayley_chart
-/
theorem one_mem_specialOrthogonalCayleyDomain :
    (1 : K) ∈ specialOrthogonalCayleyDomain := by
  change ((1 : M) + 1).det ≠ 0
  rw [← two_smul ℝ (1 : M)]
  exact det_two_identity_ne_zero

private theorem skew_one_sub_det_ne_zero (X : S) : (1 - (X : M)).det ≠ 0 := by
  have hX : (X : M)ᵀ = -(X : M) :=
    (LieAlgebra.Orthogonal.mem_so J ℝ _).mp X.property
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w hvw
  have hz : (1 - (X : M)) *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw, sub_self]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hz
  have he := Matrix.dotProduct_transpose_mulVec (X : M) (v - w) (v - w)
  rw [hX, Matrix.neg_mulVec, ← hz, dotProduct_neg] at he
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (by linarith))

private theorem matrix_mul_right_injective (B : M) (hB : B.det ≠ 0) :
    Function.Injective (fun A : M ↦ A * B) := by
  intro A C h
  have he := congrArg (· * B⁻¹) h
  simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hB)] using he

private theorem matrix_gram_injective (B : M) (hB : B.det ≠ 0) :
    Function.Injective (fun A : M ↦ Bᵀ * A * B) := by
  intro A C h
  have he := matrix_mul_right_injective B hB h
  have hBT : IsUnit Bᵀ.det := by simpa only [Matrix.det_transpose] using
    (isUnit_iff_ne_zero.mpr hB)
  have he' := congrArg (Bᵀ⁻¹ * ·) he
  simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ hBT] using he'

private def cayleyMatrix (A : M) : M := (A - 1) * (A + 1)⁻¹

private def inverseCayleyMatrix (X : M) : M := (1 + X) * (1 - X)⁻¹

private theorem cayleyMatrix_right (A : M) (hA : (A + 1).det ≠ 0) :
    cayleyMatrix A * (A + 1) = A - 1 :=
  Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hA)

private theorem cayleyMatrix_left (A : M) (hA : (A + 1).det ≠ 0) :
    (A + 1) * cayleyMatrix A = A - 1 := by
  have hcomm : (A + 1) * (A - 1) = (A - 1) * (A + 1) := by noncomm_ring
  rw [cayleyMatrix, ← mul_assoc, hcomm, Matrix.mul_nonsing_inv_cancel_right _ _
    (isUnit_iff_ne_zero.mpr hA)]

private theorem inverseCayleyMatrix_right (X : S) :
    inverseCayleyMatrix (X : M) * (1 - (X : M)) = 1 + (X : M) :=
  Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr (skew_one_sub_det_ne_zero X))

private theorem inverseCayleyMatrix_left (X : S) :
    (1 - (X : M)) * inverseCayleyMatrix (X : M) = 1 + (X : M) := by
  have hcomm : (1 - (X : M)) * (1 + (X : M)) = (1 + (X : M)) * (1 - (X : M)) := by
    noncomm_ring
  rw [inverseCayleyMatrix, ← mul_assoc, hcomm, Matrix.mul_nonsing_inv_cancel_right _ _
    (isUnit_iff_ne_zero.mpr (skew_one_sub_det_ne_zero X))]

private def cayleyCoordinate (g : specialOrthogonalCayleyDomain (J := J)) : S :=
  ⟨cayleyMatrix (g.val : M), by
    let A : M := g.val
    let B := A + 1
    let X := cayleyMatrix A
    have hg : Aᵀ * A = 1 := (Matrix.mem_orthogonalGroup_iff' J ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp g.val.property).1
    have hB : B.det ≠ 0 := g.property
    have he : X * B = A - 1 := cayleyMatrix_right A hB
    apply (LieAlgebra.Orthogonal.mem_so J ℝ _).mpr
    apply eq_neg_of_add_eq_zero_left
    apply matrix_gram_injective B hB
    change Bᵀ * (Xᵀ + X) * B = Bᵀ * 0 * B
    have hz : Bᵀ * (X + Xᵀ) * B = Bᵀ * (X * B) + (X * B)ᵀ * B := by
      rw [Matrix.transpose_mul]
      noncomm_ring
    rw [add_comm Xᵀ X, hz, he, show B = A + 1 from rfl, Matrix.transpose_sub, Matrix.transpose_add,
      Matrix.transpose_one, mul_zero, zero_mul]
    calc
      (Aᵀ + 1) * (A - 1) + (Aᵀ - 1) * (A + 1) = (Aᵀ * A - 1) + (Aᵀ * A - 1) := by
        noncomm_ring
      _ = 0 := by rw [hg, sub_self, zero_add]⟩

private def cayleyInverse (X : S) : specialOrthogonalCayleyDomain (J := J) := by
  let A : M := X
  let B := 1 - A
  let C := 1 + A
  let g := inverseCayleyMatrix A
  have hA : Aᵀ = -A := (LieAlgebra.Orthogonal.mem_so J ℝ _).mp X.property
  have hB : B.det ≠ 0 := skew_one_sub_det_ne_zero X
  have he : g * B = C := inverseCayleyMatrix_right X
  have hCB : Cᵀ = B := by simp only [C, B, Matrix.transpose_add, Matrix.transpose_one, hA, sub_eq_add_neg]
  have hBC : Bᵀ = C := by simp only [B, C, Matrix.transpose_sub, Matrix.transpose_one, hA, sub_neg_eq_add]
  have horth : gᵀ * g = 1 := by
    apply matrix_gram_injective B hB
    simp only [mul_one]
    calc
      Bᵀ * (gᵀ * g) * B = (g * B)ᵀ * (g * B) := by
        rw [Matrix.transpose_mul]
        noncomm_ring
      _ = B * C := by rw [he, hCB]
      _ = Bᵀ * B := by rw [hBC]; dsimp [B, C]; noncomm_ring
  have hdet : g.det = 1 := by
    have hdetBC : B.det = C.det := hCB.symm ▸ Matrix.det_transpose C
    have hc := congrArg Matrix.det he
    rw [Matrix.det_mul, ← hdetBC] at hc
    exact mul_right_cancel₀ hB (hc.trans (one_mul _).symm)
  have hplus : (g + 1) * B = (2 : ℝ) • (1 : M) := by
    rw [add_mul, he, one_mul, show C + B = (2 : ℝ) • (1 : M) by
      rw [two_smul]; dsimp [B, C]; abel]
  refine ⟨⟨g, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' J ℝ).mpr horth, hdet⟩⟩, ?_⟩
  change (g + 1).det ≠ 0
  have hn := congrArg Matrix.det hplus
  rw [Matrix.det_mul] at hn
  exact fun h ↦ det_two_identity_ne_zero (J := J) (by rw [← hn, h, zero_mul])

private theorem continuous_matrix_inverse_of_det_ne_zero {T : Type*} [TopologicalSpace T]
    {f : T → M} (hf : Continuous f) (h : ∀ x, (f x).det ≠ 0) :
    Continuous (fun x ↦ (f x)⁻¹) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (continuousAt_matrix_inv (f x) (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (h x))).comp
    hf.continuousAt

private def cayleyHomeomorph : specialOrthogonalCayleyDomain (J := J) ≃ₜ S where
  toFun := cayleyCoordinate
  invFun := cayleyInverse
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    let A : M := g.val
    let X := cayleyCoordinate g
    have hX : (X : M) = cayleyMatrix A := rfl
    have hA : (A + 1).det ≠ 0 := g.property
    apply matrix_mul_right_injective (1 - (X : M)) (skew_one_sub_det_ne_zero X)
    change inverseCayleyMatrix (X : M) * (1 - (X : M)) = A * (1 - (X : M))
    rw [inverseCayleyMatrix_right X, mul_sub, mul_one]
    have he := cayleyMatrix_left A hA
    rw [← hX, add_mul, one_mul] at he
    rw [show A * (X : M) = A - 1 - (X : M) from eq_sub_of_add_eq he]
    abel
  right_inv X := by
    apply Subtype.ext
    let g := cayleyInverse X
    let A : M := g.val
    have hX : A = inverseCayleyMatrix (X : M) := rfl
    have hA : (A + 1).det ≠ 0 := g.property
    apply matrix_mul_right_injective (A + 1) hA
    change cayleyMatrix A * (A + 1) = (X : M) * (A + 1)
    rw [cayleyMatrix_right A hA, mul_add, mul_one]
    have he := inverseCayleyMatrix_left X
    rw [← hX, sub_mul, one_mul] at he
    calc
      A - 1 = (1 + (X : M) + (X : M) * A) - 1 :=
        congrArg (· - 1) (sub_eq_iff_eq_add.mp he)
      _ = (X : M) * A + (X : M) := by abel
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    change Continuous (fun g : specialOrthogonalCayleyDomain (J := J) ↦ cayleyMatrix (g.val : M))
    have hA : Continuous (fun g : specialOrthogonalCayleyDomain (J := J) ↦ (g.val : M)) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (hA.sub continuous_const).mul
      (continuous_matrix_inverse_of_det_ne_zero (hA.add continuous_const) fun g ↦ g.property)
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    change Continuous (fun X : S ↦ inverseCayleyMatrix (X : M))
    have hX : Continuous (fun X : S ↦ (X : M)) := continuous_subtype_val
    exact (continuous_const.add hX).mul
      (continuous_matrix_inverse_of_det_ne_zero (continuous_const.sub hX) skew_one_sub_det_ne_zero)

private instance : Nonempty (specialOrthogonalCayleyDomain (J := J)) :=
  ⟨⟨1, one_mem_specialOrthogonalCayleyDomain⟩⟩

/-- The Cayley chart at the identity of the actual special orthogonal group.

Blueprint: unitary_shimura.special_orthogonal_cayley_chart
-/
def specialOrthogonalCayleyChart : OpenPartialHomeomorph ↥K S :=
  ((isOpen_cayleyDomain (J := J)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    Subtype.val).symm.transHomeomorph cayleyHomeomorph

/-- The source is the set on which the Cayley denominator is invertible.

Blueprint: unitary_shimura.special_orthogonal_cayley_chart
-/
theorem specialOrthogonalCayleyChart_source :
    (specialOrthogonalCayleyChart (J := J)).source = specialOrthogonalCayleyDomain := by
  simp [specialOrthogonalCayleyChart]

/-- The target is the entire space of real skew-symmetric matrices.

Blueprint: unitary_shimura.special_orthogonal_cayley_chart
-/
theorem specialOrthogonalCayleyChart_target :
    (specialOrthogonalCayleyChart (J := J)).target = Set.univ := by
  simp [specialOrthogonalCayleyChart]

/-- The forward chart is the Cayley fraction on its source.

Blueprint: unitary_shimura.special_orthogonal_cayley_chart
-/
theorem specialOrthogonalCayleyChart_apply (g : K) (hg : g ∈ specialOrthogonalCayleyDomain) :
    ((specialOrthogonalCayleyChart g : S) : M) = ((g : M) - 1) * ((g : M) + 1)⁻¹ := by
  let h := (isOpen_cayleyDomain (J := J)).isOpenEmbedding_subtypeVal
  have he := h.toOpenPartialHomeomorph_left_inv (f := Subtype.val) (x := ⟨g, hg⟩)
  change (cayleyHomeomorph ((h.toOpenPartialHomeomorph Subtype.val).symm g) : M) = _
  rw [he]
  rfl

/-- The inverse chart is the inverse Cayley fraction at every skew matrix.

Blueprint: unitary_shimura.special_orthogonal_cayley_chart
-/
theorem specialOrthogonalCayleyChart_symm_apply (X : S) :
    (((specialOrthogonalCayleyChart (J := J)).symm X : K) : M) =
      (1 + (X : M)) * (1 - (X : M))⁻¹ := by
  simp [specialOrthogonalCayleyChart, cayleyHomeomorph, cayleyInverse, inverseCayleyMatrix]

private def translatedCayleyChart (g : K) : OpenPartialHomeomorph ↥K S :=
  (Homeomorph.mulLeft g⁻¹).transOpenPartialHomeomorph specialOrthogonalCayleyChart

private theorem translatedCayleyChart_source (g : K) :
    (translatedCayleyChart g).source =
      {a : K | g⁻¹ * a ∈ specialOrthogonalCayleyDomain} := by
  simp [translatedCayleyChart, specialOrthogonalCayleyChart_source]
  rfl

private theorem translatedCayleyChart_apply (g a : K) (ha : a ∈ (translatedCayleyChart g).source) :
    ((translatedCayleyChart g a : S) : M) = cayleyMatrix (((g⁻¹ * a : K) : M)) := by
  rw [translatedCayleyChart_source] at ha
  exact specialOrthogonalCayleyChart_apply (g⁻¹ * a) ha

private theorem translatedCayleyChart_symm_apply (g : K) (X : S) :
    (((translatedCayleyChart g).symm X : K) : M) = (g : M) * inverseCayleyMatrix (X : M) := by
  change (((Homeomorph.mulLeft g⁻¹).symm (specialOrthogonalCayleyChart.symm X) : K) : M) = _
  rw [Homeomorph.mulLeft_symm, inv_inv]
  change (g : M) * ((specialOrthogonalCayleyChart.symm X : K) : M) = _
  rw [specialOrthogonalCayleyChart_symm_apply]
  rfl

/-- The atlas of left translates of the Cayley chart on the original
special orthogonal group.

Blueprint: unitary_shimura.special_orthogonal_cayley_chart
-/
@[instance_reducible]
def specialOrthogonalCayleyChartedSpace : ChartedSpace ↥S ↥K where
  atlas := range translatedCayleyChart
  chartAt := translatedCayleyChart
  mem_chart_source g := by
    rw [translatedCayleyChart_source]
    change g⁻¹ * g ∈ specialOrthogonalCayleyDomain
    rw [inv_mul_cancel]
    exact one_mem_specialOrthogonalCayleyDomain
  chart_mem_atlas g := mem_range_self g

private theorem contDiffAt_matrix_inverse (A : M) (hA : A.det ≠ 0) :
    ContDiffAt ℝ ∞ (fun B : M ↦ B⁻¹) A := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA)
  simpa only [Matrix.nonsing_inv_eq_ringInverse, hu] using (contDiffAt_ringInverse ℝ (n := ∞) u)

private def skewProjection : M →L[ℝ] S :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    (((2 : ℝ)⁻¹ • (LinearMap.id - (Matrix.transposeLinearEquiv J J ℝ ℝ).toLinearMap)).codRestrict
      S (fun A ↦ by
        apply (LieAlgebra.Orthogonal.mem_so J ℝ _).mpr
        change (((2 : ℝ)⁻¹ • (A - Aᵀ) : M))ᵀ = -((2 : ℝ)⁻¹ • (A - Aᵀ))
        rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg, neg_sub]))

private theorem skewProjection_apply_of_mem (A : M) (hA : A ∈ S) :
    (skewProjection A : M) = A := by
  change (2 : ℝ)⁻¹ • (A - Aᵀ) = A
  rw [(LieAlgebra.Orthogonal.mem_so J ℝ _).mp hA, sub_neg_eq_add, ← two_smul ℝ A,
    smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

private theorem contDiff_inverseCayleyMatrix :
    ContDiff ℝ ∞ (fun X : S ↦ inverseCayleyMatrix (X : M)) := by
  have hX : ContDiff ℝ ∞ (fun X : S ↦ (X : M)) := (S).subtypeL.contDiff
  rw [contDiff_iff_contDiffAt]
  intro X
  exact (contDiff_const.add hX).contDiffAt.mul
    ((contDiffAt_matrix_inverse _ (skew_one_sub_det_ne_zero X)).comp X
      (contDiff_const.sub hX).contDiffAt)

private theorem contDiffAt_cayleyMatrix (A : M) (hA : (A + 1).det ≠ 0) :
    ContDiffAt ℝ ∞ cayleyMatrix A :=
  (contDiff_id.sub contDiff_const).contDiffAt.mul
    ((contDiffAt_matrix_inverse _ hA).comp A (contDiff_id.add contDiff_const).contDiffAt)

local instance : ChartedSpace ↥S ↥K := specialOrthogonalCayleyChartedSpace

/-- The translated Cayley charts have smooth transitions in the inherited
special orthogonal matrix topology.

Blueprint: unitary_shimura.special_orthogonal_cayley_chart
-/
theorem specialOrthogonalCayleyIsManifold : IsManifold 𝓘(ℝ, ↥S) ∞ ↥K := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨g, rfl⟩ ⟨h, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id_eq, range_id, inter_univ]
  let F (X : S) : M := (h⁻¹ : K).val * ((g : M) * inverseCayleyMatrix (X : M))
  have hF : ContDiff ℝ ∞ F := contDiff_const.mul (contDiff_const.mul contDiff_inverseCayleyMatrix)
  have hformula (X : S) (hX : X ∈ ((translatedCayleyChart g).symm ≫ₕ translatedCayleyChart h).source) :
      (↑(((translatedCayleyChart g).symm ≫ₕ translatedCayleyChart h) X) : M) = cayleyMatrix (F X) := by
    have hmem : (translatedCayleyChart g).symm X ∈ (translatedCayleyChart h).source := hX.2
    change (↑(translatedCayleyChart h ((translatedCayleyChart g).symm X)) : M) = _
    rw [translatedCayleyChart_apply h _ hmem]
    change cayleyMatrix ((h⁻¹ : K).val * ((translatedCayleyChart g).symm X : K).val) = _
    rw [translatedCayleyChart_symm_apply]
  suffices hf : ContDiffOn ℝ ∞ (fun X : S ↦ skewProjection (cayleyMatrix (F X)))
      ((translatedCayleyChart g).symm ≫ₕ translatedCayleyChart h).source by
    apply hf.congr
    intro X hX
    apply Subtype.ext
    rw [hformula X hX]
    exact (skewProjection_apply_of_mem _ ((hformula X hX) ▸
      (((translatedCayleyChart g).symm ≫ₕ translatedCayleyChart h) X).property)).symm
  intro X hX
  have hmem : (translatedCayleyChart g).symm X ∈ (translatedCayleyChart h).source := hX.2
  rw [translatedCayleyChart_source] at hmem
  have hFX : F X = ((h⁻¹ * (translatedCayleyChart g).symm X : K) : M) := by
    change _ = (h⁻¹ : K).val * ((translatedCayleyChart g).symm X : K).val
    rw [translatedCayleyChart_symm_apply]
  have hden : (F X + 1).det ≠ 0 := by
    rw [hFX]
    exact hmem
  exact (skewProjection.contDiff.contDiffAt.comp X
    ((contDiffAt_cayleyMatrix _ hden).comp X hF.contDiffAt)).contDiffWithinAt

attribute [local instance] specialOrthogonalCayleyIsManifold

local notation "Iₛ" => 𝓘(ℝ, ↥S)
local notation "Iₘ" => 𝓘(ℝ, M)

local instance : ChartedSpace M M := chartedSpaceSelf M

local instance : ContMDiffMul Iₘ ∞ M where
  contMDiff_mul := by
    rw [← modelWithCornersSelf_prod (𝕜 := ℝ) (E := M) (F := M), chartedSpaceSelf_prod]
    have h : ContDiff ℝ ∞ (fun p : M × M ↦ p.1 * p.2) := contDiff_fst.mul contDiff_snd
    exact h.contMDiff

local instance : ContMDiffAdd Iₘ ∞ M :=
  instContMDiffAddSelf (𝕜 := ℝ) (E := M) (n := ∞)

/-- The matrix inclusion of the real special orthogonal group is smooth
in the translated Cayley atlas.

Blueprint: unitary_shimura.special_orthogonal_cayley_chart
-/
theorem contMDiff_specialOrthogonalCayley_coe :
    ContMDiff Iₛ Iₘ ∞ (fun g : K ↦ (g : M)) := by
  apply contMDiff_of_locally_contMDiffOn
  intro g
  let e := translatedCayleyChart g
  refine ⟨e.source, e.open_source, mem_chart_source S g, ?_⟩
  let F (X : S) : M := (g : M) * inverseCayleyMatrix (X : M)
  have hF : ContMDiff Iₛ Iₘ ∞ F :=
    (contDiff_const.mul contDiff_inverseCayleyMatrix).contMDiff
  have he : ContMDiffOn Iₛ Iₛ ∞ e e.source := contMDiffOn_chart (x := g)
  apply (hF.comp_contMDiffOn he).congr
  intro a ha
  change (a : M) = (g : M) * inverseCayleyMatrix ((e a : S) : M)
  rw [← translatedCayleyChart_symm_apply g (e a)]
  change (a : M) = ((e.symm (e a) : K) : M)
  rw [e.left_inv ha]

/-- Every real matrix coefficient is smooth in the Cayley atlas.

Blueprint: unitary_shimura.special_orthogonal_cayley_chart
-/
theorem contMDiff_specialOrthogonalCayley_entry (i j : J) :
    ContMDiff Iₛ 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ (g : M) i j) := by
  let L : M →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    (Matrix.entryLinearMap ℝ ℝ i j)
  exact L.contDiff.contMDiff.comp (contMDiff_specialOrthogonalCayley_coe (J := J))

set_option maxHeartbeats 900000 in
/-- The matrix criterion for the special orthogonal Cayley atlas at a point. -/
theorem contMDiffAt_into_specialOrthogonalCayley {E H N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] (f : N → K) (x : N)
    (hf : ContMDiffAt I Iₘ ∞ (fun y ↦ (f y : M)) x) : ContMDiffAt I Iₛ ∞ f x := by
  let e := translatedCayleyChart (f x)
  have hx : f x ∈ e.source := mem_chart_source S (f x)
  have hc : ContinuousAt f x := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hf.continuousAt
  apply (contMDiffAt_iff_target_of_mem_source (I := I) (I' := Iₛ) (n := ∞)
    (f := f) (y := f x) hx).mpr
  refine ⟨hc, ?_⟩
  rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  let F (y : N) : M := ((f x)⁻¹ : K).val * (f y : M)
  have hF : ContMDiffAt I Iₘ ∞ F x := contMDiffAt_const.mul hf
  have hden : (F x + 1).det ≠ 0 := by
    change ((((f x)⁻¹ * f x : K) : M) + 1).det ≠ 0
    rw [inv_mul_cancel]
    exact one_mem_specialOrthogonalCayleyDomain
  have hsm : ContMDiffAt I Iₛ ∞ (fun y ↦ skewProjection (cayleyMatrix (F y))) x :=
    skewProjection.contDiff.contMDiff.contMDiffAt.comp x
      ((contDiffAt_cayleyMatrix _ hden).contMDiffAt.comp x hF)
  apply hsm.congr_of_eventuallyEq
  filter_upwards [hc (e.open_source.mem_nhds hx)] with y hy
  change e (f y) = skewProjection (cayleyMatrix (F y))
  apply Subtype.ext
  have he : ((e (f y) : S) : M) = cayleyMatrix (F y) :=
    translatedCayleyChart_apply (f x) (f y) hy
  rw [← he, skewProjection_apply_of_mem _ (e (f y)).property]

/-- Smoothness into the Cayley atlas follows from smoothness as a matrix map.

Blueprint: unitary_shimura.special_orthogonal_cayley_chart
-/
theorem contMDiff_into_specialOrthogonalCayley {E H N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] (f : N → K)
    (hf : ContMDiff I Iₘ ∞ (fun x ↦ (f x : M))) : ContMDiff I Iₛ ∞ f :=
  fun x ↦ contMDiffAt_into_specialOrthogonalCayley f x hf.contMDiffAt

/-- Smoothness into the Cayley atlas can be verified on each matrix
coefficient of the map.

Blueprint: unitary_shimura.special_orthogonal_cayley_chart
-/
theorem contMDiff_into_specialOrthogonalCayley_of_entries {E H N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] (f : N → K)
    (hf : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ (f x : M) i j)) :
    ContMDiff I Iₛ ∞ f := by
  apply contMDiff_into_specialOrthogonalCayley (J := J) f
  have hs (i j : J) : ContMDiff I Iₘ ∞ (fun x ↦ Matrix.single i j ((f x : M) i j)) := by
    let L : ℝ →L[ℝ] M := LinearMap.toContinuousLinearMap (𝕜 := ℝ) (Matrix.singleLinearMap ℝ i j)
    exact L.contDiff.contMDiff.comp (hf i j)
  refine (contMDiff_finsetSum (t := Finset.univ) fun i _ ↦
    contMDiff_finsetSum (t := Finset.univ) fun j _ ↦ hs i j).congr ?_
  exact fun x ↦ Matrix.matrix_eq_sum_single (f x : M)

/-- The real special orthogonal group is a Lie group for the translated
Cayley atlas on its original topology.

Blueprint: unitary_shimura.special_orthogonal_cayley_chart
-/
theorem specialOrthogonalCayleyLieGroup : LieGroup Iₛ ∞ ↥K where
  contMDiff_mul := by
    apply contMDiff_into_specialOrthogonalCayley (J := J) (fun p : ↥K × ↥K ↦ p.1 * p.2)
    exact ((contMDiff_specialOrthogonalCayley_coe (J := J)).comp contMDiff_fst).mul
      ((contMDiff_specialOrthogonalCayley_coe (J := J)).comp contMDiff_snd)
  contMDiff_inv := by
    apply contMDiff_into_specialOrthogonalCayley (J := J) (fun g : K ↦ g⁻¹)
    let T : M →L[ℝ] M := LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      (Matrix.transposeLinearEquiv J J ℝ ℝ).toLinearMap
    exact T.contDiff.contMDiff.comp (contMDiff_specialOrthogonalCayley_coe (J := J))

/-- The original special orthogonal group is compact in its inherited
matrix topology.

Blueprint: unitary_shimura.special_orthogonal_cayley_chart
-/
theorem compactSpace_standardSpecialOrthogonal : CompactSpace ↥K := by
  apply isCompact_iff_compactSpace.mp
  have hbox : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  refine hbox.matrix.of_isClosed_subset ?_ ?_
  · have heq : (K : Set M) =
        {A | A * Aᵀ = 1} ∩ {A | A.det = 1} := by
      ext A
      simp [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    rw [heq]
    exact (isClosed_eq (continuous_id.mul continuous_id.matrix_transpose) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  · intro A hA i j
    have h := congrArg (fun B : M ↦ B i i) <|
      (Matrix.mem_orthogonalGroup_iff J ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hA).1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
    have hle : A i j * A i j ≤ 1 := h ▸ Finset.single_le_sum
      (f := fun k ↦ A i k * A i k) (fun k _ ↦ mul_self_nonneg (A i k)) (Finset.mem_univ j)
    exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr hle)

/-- The differential of the matrix-valued inverse Cayley chart at zero
is twice the inclusion of the skew-symmetric matrices.

Blueprint: unitary_shimura.special_orthogonal_cayley_chart
-/
theorem hasFDerivAt_specialOrthogonalInverseCayley_zero :
    HasFDerivAt (fun X : S ↦ ((specialOrthogonalCayleyChart.symm X : K) : M))
      ((2 : ℝ) • (S).subtypeL) (0 : S) := by
  let L : S →L[ℝ] M := (S).subtypeL
  have hplus : HasFDerivAt (fun X : S ↦ (1 : M) + L X) L 0 :=
    (hasFDerivAt_const_add_iff (1 : M)).mpr L.hasFDerivAt
  have hminus : HasFDerivAt (fun X : S ↦ (1 : M) - L X) (-L) 0 :=
    L.hasFDerivAt.const_sub 1
  have hinv : HasFDerivAt (fun A : M ↦ A⁻¹) (-ContinuousLinearMap.id ℝ M) (1 : M) := by
    rw [show (fun A : M ↦ A⁻¹) = Ring.inverse from funext Matrix.nonsing_inv_eq_ringInverse]
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Mˣ)
    have hd : ContinuousLinearMap.mulLeftRight ℝ M (1 : M) (1 : M) =
        ContinuousLinearMap.id ℝ M := by
      ext A i j
      simp
    change HasFDerivAt Ring.inverse (-ContinuousLinearMap.mulLeftRight ℝ M 1 1) (1 : M) at h
    rw [hd] at h
    exact h
  have hi : HasFDerivAt (fun X : S ↦ ((1 : M) - L X)⁻¹) L 0 := by
    have h : HasFDerivAt (fun A : M ↦ A⁻¹) (-ContinuousLinearMap.id ℝ M) (1 - L 0) := by
      simpa only [map_zero, sub_zero] using hinv
    have hc := h.comp (0 : S) hminus
    rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.id_comp, neg_neg] at hc
    exact hc
  have he : (fun X : S ↦ ((specialOrthogonalCayleyChart.symm X : K) : M)) =
      (fun X : S ↦ (1 : M) + L X) * (fun X : S ↦ ((1 : M) - L X)⁻¹) :=
    funext (fun X ↦ specialOrthogonalCayleyChart_symm_apply X)
  have hd : (1 + L 0) • L + MulOpposite.op (1 - L 0)⁻¹ • L = (2 : ℝ) • (S).subtypeL := by
    simp [two_smul, L]
  rw [he, ← hd]
  exact hplus.mul' hi

/-- In the preferred Cayley coordinates at the identity, the matrix
inclusion has differential twice the inclusion of the skew matrices.

Blueprint: unitary_shimura.special_orthogonal_cayley_chart
-/
theorem mfderiv_specialOrthogonalCayley_coe_one :
    mfderiv Iₛ Iₘ (fun g : K ↦ (g : M)) (1 : K) =
      (2 : ℝ) • (S).subtypeL := by
  let f := fun g : K ↦ (g : M)
  have hd : MDifferentiableAt Iₛ Iₘ f (1 : K) :=
    contMDiff_specialOrthogonalCayley_coe.mdifferentiableAt (by simp)
  have hmf : mfderiv Iₛ Iₘ f (1 : K) =
      fderivWithin ℝ (writtenInExtChartAt Iₛ Iₘ (1 : K) f) (range Iₛ)
        (extChartAt Iₛ (1 : K) 1) := if_pos hd
  have hcenter : extChartAt Iₛ (1 : K) 1 = 0 := by
    apply Subtype.ext
    change ((translatedCayleyChart (1 : K) 1 : S) : M) = 0
    rw [translatedCayleyChart_apply _ _ (mem_chart_source S (1 : K))]
    simp [cayleyMatrix]
  have hformula : writtenInExtChartAt Iₛ Iₘ (1 : K) f =
      fun X : S ↦ ((specialOrthogonalCayleyChart.symm X : K) : M) := by
    funext X
    change (((translatedCayleyChart (1 : K)).symm X : K) : M) =
      ((specialOrthogonalCayleyChart.symm X : K) : M)
    rw [translatedCayleyChart_symm_apply, specialOrthogonalCayleyChart_symm_apply]
    simp [inverseCayleyMatrix]
  rw [hmf, hformula, hcenter, show range Iₛ = univ from range_id, fderivWithin_univ]
  exact hasFDerivAt_specialOrthogonalInverseCayley_zero.fderiv

set_option backward.isDefEq.respectTransparency false in
/-- The matrix velocity of a smooth curve through the identity is
twice its velocity in Cayley coordinates.

Blueprint: unitary_shimura.special_orthogonal_cayley_chart
-/
theorem hasDerivAt_specialOrthogonalCayley_curve
    (γ : ℝ → ↥K) (hs : ContMDiff 𝓘(ℝ, ℝ) Iₛ ∞ γ) (h₀ : γ 0 = 1) :
    HasDerivAt (fun t ↦ (γ t : M))
      (((2 : ℝ) • (S).subtypeL) (show ↥S from mfderiv 𝓘(ℝ, ℝ) Iₛ γ 0 (1 : ℝ))) 0 := by
  have hd : HasDerivAt (fun t ↦ (γ t : M))
      (mfderiv 𝓘(ℝ, ℝ) Iₘ (fun t ↦ (γ t : M)) 0 (1 : ℝ)) 0 :=
    (((contMDiff_specialOrthogonalCayley_coe.comp hs).mdifferentiableAt
      (by simp)).differentiableAt.hasDerivAt).congr_deriv
      (by rw [mfderiv_eq_fderiv]; rfl)
  have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := Iₛ) (I'' := Iₘ) (0 : ℝ)
    ((contMDiff_specialOrthogonalCayley_coe (J := J)).mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))
  change mfderiv 𝓘(ℝ, ℝ) Iₘ (fun t ↦ (γ t : M)) 0 =
    (mfderiv Iₛ Iₘ (fun g : K ↦ (g : M)) (γ 0)).comp (mfderiv 𝓘(ℝ, ℝ) Iₛ γ 0) at hc
  rw [h₀, mfderiv_specialOrthogonalCayley_coe_one] at hc
  rw [hc] at hd
  exact hd

attribute [local instance] specialOrthogonalCayleyLieGroup

local instance : LieGroup Iₛ (minSmoothness ℝ 3) ↥K :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The matrix differential of the standard compact group is a Lie
algebra equivalence with the skew-symmetric matrices. In the tangent
coordinates of the Cayley chart this differential is multiplication
by two.

Blueprint: unitary_shimura.special_orthogonal_cayley_chart
-/
theorem exists_specialOrthogonalCayleyLieEquiv_so :
    ∃ e : GroupLieAlgebra Iₛ ↥K ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so J ℝ,
      ∀ X : GroupLieAlgebra Iₛ ↥K,
        (e X : M) = (2 : ℝ) • ((show ↥S from X) : M) := by
  let : CompleteSpace M := FiniteDimensional.complete ℝ _
  let : CompleteSpace ↥S := FiniteDimensional.complete ℝ _
  let q : ↥K →* Mˣ := (Matrix.specialOrthogonalGroup J ℝ).subtype.toHomUnits
  have hq : ContMDiff Iₛ Iₘ ∞ q := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact contMDiff_specialOrthogonalCayley_coe (J := J)
  let D : GroupLieAlgebra Iₛ ↥K →ₗ⁅ℝ⁆ M :=
    LieGroups.unitsLieAlgebraEquiv.toLieHom.comp (LieGroups.homLieHom q hq)
  have hD (X : GroupLieAlgebra Iₛ ↥K) : D X = (2 : ℝ) • ((show ↥S from X) : M) := by
    have hv : MDifferentiableAt Iₘ Iₘ (Units.val : Mˣ → M) (1 : Mˣ) :=
      (Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).mdifferentiableAt (by simp)
    have hc := mfderiv_comp (I := Iₛ) (I' := Iₘ) (I'' := Iₘ) (1 : K)
      (show MDifferentiableAt Iₘ Iₘ (Units.val : Mˣ → M) (q 1) by rw [q.map_one]; exact hv)
      (hq.mdifferentiableAt (by simp))
    change mfderiv Iₛ Iₘ (fun g : K ↦ (g : M)) (1 : K) =
      (mfderiv Iₘ Iₘ (Units.val : Mˣ → M) (q 1)).comp (mfderiv Iₛ Iₘ q (1 : K)) at hc
    rw [mfderiv_specialOrthogonalCayley_coe_one, q.map_one] at hc
    calc
      D X = mfderiv Iₘ Iₘ (Units.val : Mˣ → M) (1 : Mˣ)
          (mfderiv Iₛ Iₘ q (1 : K) X) :=
        DFunLike.congr_fun (LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val (A := M))
          (LieGroups.homLieDifferential (I := Iₛ) (J := Iₘ) q X)
      _ = (2 : ℝ) • ((show ↥S from X) : M) := (DFunLike.congr_fun hc X).symm
  let L := LieAlgebra.Orthogonal.so J ℝ
  let F : GroupLieAlgebra Iₛ ↥K →ₗ⁅ℝ⁆ L :=
    { D.toLinearMap.codRestrict L.toSubmodule (fun X ↦ by
        change D X ∈ L
        rw [hD]
        exact L.smul_mem (2 : ℝ) (show ((show ↥S from X) : M) ∈ L from
          (show ↥S from X).property)) with
      map_lie' := fun {X Y} ↦ Subtype.ext (D.map_lie X Y) }
  have hF (X : GroupLieAlgebra Iₛ ↥K) : F X = (2 : ℝ) • (show ↥L from X) :=
    Subtype.ext (hD X)
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have hbij : Function.Bijective F := by
    constructor
    · intro X Y h
      rw [hF X, hF Y] at h
      exact smul_right_injective _ htwo h
    · intro Y
      refine ⟨(2 : ℝ)⁻¹ • (show ↥S from Y), ?_⟩
      rw [hF, smul_smul, mul_inv_cancel₀ htwo, one_smul]
  exact ⟨LieEquiv.ofBijective F hbij, hD⟩

namespace SpecialOrthogonalCayley

scoped instance chartedSpace : ChartedSpace ↥S ↥K := specialOrthogonalCayleyChartedSpace

scoped instance lieGroup : LieGroup Iₛ ∞ ↥K := specialOrthogonalCayleyLieGroup

scoped instance compactSpace : CompactSpace ↥K := compactSpace_standardSpecialOrthogonal

scoped instance pathConnectedSpace : PathConnectedSpace ↥K :=
  pathConnectedSpace_standardSpecialOrthogonal

end SpecialOrthogonalCayley

end Langlands.RealCoveringGroups

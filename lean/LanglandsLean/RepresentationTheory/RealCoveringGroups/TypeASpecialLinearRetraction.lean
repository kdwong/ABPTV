import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialLinearCofactorChart
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAPositiveDeterminant
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-! # Smooth restriction to the real special linear group -/

noncomputable section

open Matrix Filter Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialLinearCofactor

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℝ
local notation "GL" => Matrix.GeneralLinearGroup J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "S" => specialLinearCofactorSpace
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "Iₗ" j => 𝓘(ℝ, ↥(S j))

private def determinantMagnitudeRoot (g : GL) : ℝ :=
  |(g : M).det| ^ ((Fintype.card J : ℝ)⁻¹)

private theorem determinantMagnitudeRoot_pos (g : GL) :
    0 < determinantMagnitudeRoot g :=
  Real.rpow_pos_of_pos (abs_pos.mpr (GeneralLinearGroup.det_ne_zero g)) _

private theorem determinantMagnitudeRoot_pow (j : J) (g : GL) :
    determinantMagnitudeRoot g ^ Fintype.card J = |(g : M).det| := by
  have : Nonempty J := ⟨j⟩
  have hn : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [determinantMagnitudeRoot, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
    inv_mul_cancel₀ hn, Real.rpow_one]

private def determinantSignCorrection (j : J) (g : GL) : GL :=
  if 0 < (g : M).det then 1 else typeAOrthogonalDeterminantRepresentative j

private theorem det_corrected (j : J) (g : GL) :
    ((determinantSignCorrection j g * g : GL) : M).det = |(g : M).det| := by
  by_cases h : 0 < (g : M).det
  · simp only [determinantSignCorrection, if_pos h, one_mul, abs_of_pos h]
  · have hn := lt_of_le_of_ne (le_of_not_gt h) (GeneralLinearGroup.det_ne_zero g)
    simp only [determinantSignCorrection, if_neg h, Units.val_mul, Matrix.det_mul,
      abs_of_neg hn]
    change (GeneralLinearGroup.det (typeAOrthogonalDeterminantRepresentative j) : ℝ) *
      (g : M).det = -(g : M).det
    rw [typeAOrthogonalDeterminantRepresentative_det, neg_one_mul]

/-- Correcting the determinant sign and dividing by its positive
absolute-value root gives a special linear matrix.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
def typeASpecialLinearRetraction (j : J) (g : GL) : SL :=
  ⟨(determinantMagnitudeRoot g)⁻¹ • ((determinantSignCorrection j g * g : GL) : M), by
    rw [Matrix.det_smul, det_corrected, inv_pow, determinantMagnitudeRoot_pow j]
    exact inv_mul_cancel₀ (abs_ne_zero.mpr (GeneralLinearGroup.det_ne_zero g))⟩

private theorem contMDiff_typeAGeneralLinear_det :
    ContMDiff Iₘ 𝓘(ℝ, ℝ) ∞ (fun g : GL ↦ (g : M).det) := by
  have hd : ContDiff ℝ ∞ (fun A : M ↦ A.det) := by
    simp_rw [Matrix.det_apply']
    apply ContDiff.sum
    intro p hp
    exact contDiff_const.mul (contDiff_prod fun i _ ↦
      (Matrix.entryLinearMap ℝ ℝ (p i) i).toContinuousLinearMap.contDiff)
  exact hd.contMDiff.comp Units.contMDiff_val

private theorem contMDiff_determinantMagnitudeRoot :
    ContMDiff Iₘ 𝓘(ℝ, ℝ) ∞ (determinantMagnitudeRoot (J := J)) := by
  have hlog : ContMDiff Iₘ 𝓘(ℝ, ℝ) ∞ (fun g : GL ↦ Real.log (g : M).det) := by
    intro g
    have hp : ContDiffAt ℝ ∞ Real.log ((g : M).det) :=
      Real.contDiffAt_log.mpr (GeneralLinearGroup.det_ne_zero g)
    exact hp.contMDiffAt.comp g (contMDiff_typeAGeneralLinear_det g)
  have hExp : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.exp (t * (Fintype.card J : ℝ)⁻¹)) :=
    Real.contDiff_exp.comp (contDiff_id.mul contDiff_const)
  apply (hExp.contMDiff.comp hlog).congr
  intro g
  change |(g : M).det| ^ (Fintype.card J : ℝ)⁻¹ =
    Real.exp (Real.log (g : M).det * (Fintype.card J : ℝ)⁻¹)
  rw [Real.rpow_def_of_pos (abs_pos.mpr (GeneralLinearGroup.det_ne_zero g)), Real.log_abs]

set_option backward.isDefEq.respectTransparency false in
/-- The determinant normalization is smooth in the matrix and cofactor atlases.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
theorem contMDiff_typeASpecialLinearRetraction (j : J) :
    ContMDiff Iₘ (Iₗ j) ∞ (typeASpecialLinearRetraction j) := by
  apply contMDiff_into_specialLinearCofactor j (typeASpecialLinearRetraction j)
  have hc : ContMDiff Iₘ 𝓘(ℝ, ℝ) ∞ (fun g : GL ↦ (determinantMagnitudeRoot g)⁻¹) :=
    contMDiff_determinantMagnitudeRoot.inv₀ (fun g ↦ (determinantMagnitudeRoot_pos g).ne')
  have hv : ContMDiff Iₘ Iₘ ∞ (fun g : GL ↦ (g : M)) := Units.contMDiff_val
  suffices hp : ContMDiff Iₘ Iₘ ∞
      (fun g : GL ↦ ((determinantSignCorrection j g * g : GL) : M)) from hc.smul hp
  intro g
  by_cases h : 0 < (g : M).det
  · apply (hv g).congr_of_eventuallyEq
    have hsign : ∀ᶠ x : GL in 𝓝 g, 0 < (x : M).det :=
      (isOpen_lt continuous_const contMDiff_typeAGeneralLinear_det.continuous).mem_nhds h
    filter_upwards [hsign] with x hx
    rw [determinantSignCorrection, if_pos hx, one_mul]
  · have hn := lt_of_le_of_ne (le_of_not_gt h) (GeneralLinearGroup.det_ne_zero g)
    let R : M := (typeAOrthogonalDeterminantRepresentative j : GL)
    have hm : ContDiff ℝ ∞ (fun A : M ↦ R * A) := contDiff_const.mul contDiff_id
    have hs : ContMDiff Iₘ Iₘ ∞ (fun x : GL ↦ R * (x : M)) := hm.contMDiff.comp hv
    apply (hs g).congr_of_eventuallyEq
    have hsign : ∀ᶠ x : GL in 𝓝 g, (x : M).det < 0 :=
      (isOpen_lt contMDiff_typeAGeneralLinear_det.continuous continuous_const).mem_nhds hn
    filter_upwards [hsign] with x hx
    rw [determinantSignCorrection, if_neg hx.not_gt]
    rfl

/-- The determinant normalization is the identity on the special linear group.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
theorem typeASpecialLinearRetraction_toGL (j : J) (s : SL) :
    typeASpecialLinearRetraction j (SpecialLinearGroup.toGL s) = s := by
  apply Subtype.ext
  have hd : ((SpecialLinearGroup.toGL s : GL) : M).det = 1 := s.property
  simp only [typeASpecialLinearRetraction, determinantMagnitudeRoot, hd, abs_one,
    Real.one_rpow, inv_one, determinantSignCorrection, zero_lt_one, if_pos, one_mul, one_smul]
  rfl

private theorem determinantSignCorrection_matrix (j : J) (g : GL) :
    ((determinantSignCorrection j g)⁻¹ : GL).val.IsDiag ∧
      ∀ i, |((determinantSignCorrection j g)⁻¹ : GL).val i i| = 1 := by
  unfold determinantSignCorrection
  split_ifs
  · change (1 : M).IsDiag ∧ ∀ i : J, |(1 : M) i i| = 1
    exact ⟨Matrix.isDiag_one, fun i ↦ by simp⟩
  · change (Matrix.diagonal (fun i : J ↦ if i = j then (-1 : ℝ) else 1)).IsDiag ∧ _
    refine ⟨Matrix.isDiag_diagonal _, fun i ↦ ?_⟩
    change |Matrix.diagonal (fun i : J ↦ if i = j then (-1 : ℝ) else 1) i i| = 1
    rw [Matrix.diagonal_apply_eq]
    split_ifs <;> simp

/-- Every general linear matrix factors as a diagonal matrix whose entries
have equal absolute value, followed by its special linear normalization.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
theorem exists_typeASpecialLinearRetraction_diagonal_factor (j : J) (g : GL) :
    ∃ d : GL, (d : M).IsDiag ∧
      (∀ i, |(d : M) i i| = |(g : M).det| ^ ((Fintype.card J : ℝ)⁻¹)) ∧
      d * SpecialLinearGroup.toGL (typeASpecialLinearRetraction j g) = g := by
  let c := determinantMagnitudeRoot g
  let C := determinantSignCorrection j g
  let d := GeneralLinearGroup.scalar J (Units.mk0 c (determinantMagnitudeRoot_pos g).ne') * C⁻¹
  have hM : (d : M) = c • (C⁻¹ : GL).val := by
    change ((GeneralLinearGroup.scalar J (Units.mk0 c _)) : GL).val * (C⁻¹ : GL).val = _
    rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← smul_eq_diagonal_mul]
    rfl
  obtain ⟨hdiag, hcoeff⟩ := determinantSignCorrection_matrix j g
  refine ⟨d, ?_, ?_, ?_⟩
  · rw [hM]
    exact Matrix.IsDiag.smul c hdiag
  · intro i
    rw [hM, Matrix.smul_apply, smul_eq_mul, abs_mul, hcoeff,
      abs_of_pos (determinantMagnitudeRoot_pos g), mul_one]
    rfl
  · apply Units.ext
    change (d : M) * (c⁻¹ • ((C * g : GL) : M)) = (g : M)
    rw [hM, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      mul_inv_cancel₀ (determinantMagnitudeRoot_pos g).ne', one_smul]
    change ((C⁻¹ * (C * g) : GL) : M) = _
    rw [inv_mul_cancel_left]

/-- On the orthogonal group the normalization takes values in the special
orthogonal group.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
theorem typeASpecialLinearRetraction_mem_specialOrthogonal (j : J) (g : GL)
    (hg : (g : M) ∈ Matrix.orthogonalGroup J ℝ) :
    (typeASpecialLinearRetraction j g).val ∈ Matrix.specialOrthogonalGroup J ℝ := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff J ℝ).mp hg)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have ha : |(g : M).det| = 1 := by
    rcases mul_self_eq_one_iff.mp h with hd | hd <;> simp [hd]
  have hc : determinantMagnitudeRoot g = 1 := by
    rw [determinantMagnitudeRoot, ha, Real.one_rpow]
  have hC : ((determinantSignCorrection j g : GL) : M) ∈ Matrix.orthogonalGroup J ℝ := by
    unfold determinantSignCorrection
    split_ifs
    · exact (Matrix.orthogonalGroup J ℝ).one_mem
    · exact typeAOrthogonalDeterminantRepresentative_orthogonal j
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, (typeASpecialLinearRetraction j g).property⟩
  change (determinantMagnitudeRoot g)⁻¹ •
      ((determinantSignCorrection j g * g : GL) : M) ∈ Matrix.orthogonalGroup J ℝ
  rw [hc, inv_one, one_smul]
  exact (Matrix.orthogonalGroup J ℝ).mul_mem hC hg

end Langlands.RealCoveringGroups

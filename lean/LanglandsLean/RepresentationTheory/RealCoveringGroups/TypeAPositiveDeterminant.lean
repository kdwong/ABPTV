import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Decomposition of positive determinant matrices into a scalar and a special linear matrix -/

noncomputable section

namespace Langlands.RealCoveringGroups

open Matrix

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

local notation "M" => Matrix J J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "GL" => Matrix.GeneralLinearGroup J ℝ
local notation "P" => Units.posSubgroup ℝ
local notation "G" => Matrix.GLPos J ℝ

private def positiveScalarTimesSpecialLinear : P × SL →* G where
  toFun x := ⟨GeneralLinearGroup.scalar J x.1.val * SpecialLinearGroup.toGL x.2, by
    rw [Matrix.mem_glpos, map_mul, GeneralLinearGroup.det_scalar, Units.val_mul, Units.val_pow_eq_pow_val]
    change 0 < (x.1.val.val : ℝ) ^ Fintype.card J * (x.2.val : M).det
    rw [x.2.property, mul_one]
    exact pow_pos x.1.property _⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' x y := by
    apply Subtype.ext
    change GeneralLinearGroup.scalar J (x.1.val * y.1.val) *
      SpecialLinearGroup.toGL (x.2 * y.2) =
      (GeneralLinearGroup.scalar J x.1.val * SpecialLinearGroup.toGL x.2) *
        (GeneralLinearGroup.scalar J y.1.val * SpecialLinearGroup.toGL y.2)
    rw [map_mul, map_mul]
    calc
      _ = GeneralLinearGroup.scalar J x.1.val *
          ((GeneralLinearGroup.scalar J y.1.val * SpecialLinearGroup.toGL x.2) *
            SpecialLinearGroup.toGL y.2) := by simp only [mul_assoc]
      _ = _ := by
        rw [GeneralLinearGroup.scalar_commute y.1.val (SpecialLinearGroup.toGL x.2)]
        simp only [mul_assoc]

omit [Nonempty J] in
private theorem positiveScalarTimesSpecialLinear_matrix (x : P × SL) :
    ((positiveScalarTimesSpecialLinear x).val : M) = x.1.val.val • (x.2.val : M) := by
  change ((GeneralLinearGroup.scalar J x.1.val : GL).val * x.2.val) = _
  rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← smul_eq_diagonal_mul]

private theorem positiveScalarTimesSpecialLinear_bijective :
    Function.Bijective (positiveScalarTimesSpecialLinear (J := J)) := by
  have hn : Fintype.card J ≠ 0 := Fintype.card_ne_zero
  have hnR : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast hn
  constructor
  · intro x y hxy
    have hM := congrArg (fun z : G ↦ (z.val : M)) hxy
    rw [positiveScalarTimesSpecialLinear_matrix, positiveScalarTimesSpecialLinear_matrix] at hM
    have hp := congrArg Matrix.det hM
    simp only [Matrix.det_smul, x.2.property, y.2.property, mul_one] at hp
    have hs : x.1.val.val = y.1.val.val :=
      (pow_left_inj₀ (show 0 < x.1.val.val from x.1.property).le
        (show 0 < y.1.val.val from y.1.property).le hn).mp hp
    apply Prod.ext
    · exact Subtype.ext (Units.ext hs)
    · apply Subtype.ext
      rw [← hs] at hM
      have hs' : (x.1.val.val : ℝ) ≠ 0 := Units.ne_zero x.1.val
      have he := congrArg (fun A : M ↦ x.1.val.val⁻¹ • A) hM
      simpa only [smul_smul, inv_mul_cancel₀ hs', one_smul] using he
  · intro g
    let d : ℝ := (g.val : M).det
    have hd : 0 < d := g.property
    let r := d ^ (Fintype.card J : ℝ)⁻¹
    have hr : 0 < r := Real.rpow_pos_of_pos hd _
    have hrn : r ^ Fintype.card J = d := by
      change (d ^ (Fintype.card J : ℝ)⁻¹) ^ Fintype.card J = d
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le, inv_mul_cancel₀ hnR, Real.rpow_one]
    have hz : (r⁻¹ • (g.val : M)).det = 1 := by
      rw [Matrix.det_smul, inv_pow, hrn]
      exact inv_mul_cancel₀ hd.ne'
    let u : P := ⟨Units.mk0 r hr.ne', hr⟩
    let s : SL := ⟨r⁻¹ • (g.val : M), hz⟩
    refine ⟨(u, s), Subtype.ext (Units.ext ?_)⟩
    rw [positiveScalarTimesSpecialLinear_matrix]
    change r • (r⁻¹ • (g.val : M)) = _
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

/-- Multiplication gives the direct product of positive scalars and the special linear group.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
def positiveScalarSpecialLinearEquiv : P × SL ≃* G :=
  MulEquiv.ofBijective positiveScalarTimesSpecialLinear positiveScalarTimesSpecialLinear_bijective

/-- The product isomorphism sends a scalar and a special linear matrix to their product.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
theorem positiveScalarSpecialLinearEquiv_matrix (x : P × SL) :
    (((positiveScalarSpecialLinearEquiv x).val : GL) : M) = x.1.val.val • (x.2.val : M) :=
  positiveScalarTimesSpecialLinear_matrix x

/-- The product isomorphism restricts to the standard inclusion of the
special linear group on the second factor.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
theorem positiveScalarSpecialLinearEquiv_one (s : SL) :
    positiveScalarSpecialLinearEquiv ((1 : P), s) = SpecialLinearGroup.toGLPos s := by
  apply Subtype.ext
  apply Units.ext
  rw [positiveScalarSpecialLinearEquiv_matrix]
  change (1 : ℝ) • (s.val : M) = s.val
  exact one_smul ℝ _

section OrthogonalRepresentative

omit [Nonempty J]

private def coordinateSign (j i : J) : ℝ :=
  if i = j then -1 else 1

omit [Fintype J] in
private theorem coordinateSign_mul_self (j i : J) :
    coordinateSign j i * coordinateSign j i = 1 := by
  simp only [coordinateSign]
  split_ifs <;> simp

private theorem coordinateSign_diagonal_square (j : J) :
    Matrix.diagonal (coordinateSign j) * Matrix.diagonal (coordinateSign j) = (1 : M) := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
  exact funext (coordinateSign_mul_self j)

/-- The coordinate reflection obtained by changing the sign of the chosen coordinate.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
def typeAOrthogonalDeterminantRepresentative (j : J) : GL :=
  ⟨Matrix.diagonal (coordinateSign j), Matrix.diagonal (coordinateSign j),
    coordinateSign_diagonal_square j, coordinateSign_diagonal_square j⟩

/-- The coordinate reflection is orthogonal.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
theorem typeAOrthogonalDeterminantRepresentative_orthogonal (j : J) :
    ((typeAOrthogonalDeterminantRepresentative j : GL) : M) ∈ Matrix.orthogonalGroup J ℝ := by
  apply (Matrix.mem_orthogonalGroup_iff J ℝ).mpr
  change Matrix.diagonal (coordinateSign j) * (Matrix.diagonal (coordinateSign j))ᵀ = 1
  rw [Matrix.diagonal_transpose]
  exact coordinateSign_diagonal_square j

/-- The coordinate reflection has determinant minus one.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
theorem typeAOrthogonalDeterminantRepresentative_det (j : J) :
    (GeneralLinearGroup.det (typeAOrthogonalDeterminantRepresentative j) : ℝ) = -1 := by
  change (Matrix.diagonal (coordinateSign j)).det = -1
  simp [Matrix.det_diagonal, coordinateSign]

/-- Multiplication by the coordinate reflection changes the sign of the determinant.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
theorem typeAOrthogonalDeterminantRepresentative_mul_mem_glpos (j : J) (g : GL) :
    typeAOrthogonalDeterminantRepresentative j * g ∈ Matrix.GLPos J ℝ ↔
      (GeneralLinearGroup.det g : ℝ) < 0 := by
  rw [Matrix.mem_glpos, map_mul, Units.val_mul, typeAOrthogonalDeterminantRepresentative_det,
    neg_one_mul, neg_pos]

end OrthogonalRepresentative

end Langlands.RealCoveringGroups

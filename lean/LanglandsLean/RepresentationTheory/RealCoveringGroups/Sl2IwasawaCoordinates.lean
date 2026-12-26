import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneRotationLift

/-!
# Continuous Iwasawa coordinates on the actual real special linear group

The home node is `unitary_shimura.sl2_iwasawa_coordinates`, in
`RepresentationTheory.RealCoveringGroups`. All matrices belong to Ma's
existing `RealSL 2`, with Mathlib's original matrix topology. The diagonal
and upper unipotent maps use the existing `diag2` and `transvection`.
The circle rotation has the clockwise convention of `sl2Rotation`.

The coordinates are the literal first-column radius, normalized circle
coordinate, logarithmic radius, and upper unipotent parameter. No alternate
matrix-group carrier or topology is introduced. Private coefficient
comparisons are deliberately unmarked.
-/

noncomputable section
open scoped Matrix

namespace Langlands.RealCoveringGroups

/-- The clockwise circle rotation is the actual matrix with rows
`[re z, im z]` and `[-im z, re z]`.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
def sl2CircleRotation (z : Circle) : RealCoveringGroup.RealSL 2 :=
  ⟨!![(z : ℂ).re, (z : ℂ).im; -(z : ℂ).im, (z : ℂ).re], by
    have hz := Circle.normSq_coe z
    rw [Complex.normSq_apply] at hz
    rw [Matrix.det_fin_two]
    change (z : ℂ).re * (z : ℂ).re - (z : ℂ).im * (-(z : ℂ).im) = 1
    nlinarith⟩

/-- The positive diagonal map is the existing diagonal special-linear
matrix at `exp t`, hence has diagonal entries `exp t` and `exp (-t)`.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
def sl2Diagonal (t : ℝ) : RealCoveringGroup.RealSL 2 :=
  Matrix.SpecialLinearGroup.diag2 (Real.exp t) (Real.exp_ne_zero t)

/-- The upper unipotent map is Mathlib's existing `(0,1)` transvection.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
def sl2Unipotent (x : ℝ) : RealCoveringGroup.RealSL 2 :=
  Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) (by decide) x

theorem sl2Diagonal_matrix (t : ℝ) :
    (sl2Diagonal t : Matrix (Fin 2) (Fin 2) ℝ) = !![Real.exp t, 0; 0, Real.exp (-t)] := by
  rw [sl2Diagonal, Matrix.SpecialLinearGroup.diag2_coe']
  simp [Real.exp_neg]

theorem sl2Unipotent_matrix (x : ℝ) :
    (sl2Unipotent x : Matrix (Fin 2) (Fin 2) ℝ) = !![1, x; 0, 1] := by
  rw [sl2Unipotent, Matrix.SpecialLinearGroup.transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single]

/-- Circle exponentiation gives exactly the existing real rotation curve.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
theorem sl2CircleRotation_exp (t : ℝ) : sl2CircleRotation (Circle.exp t) = sl2Rotation t := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2CircleRotation, sl2Rotation, Circle.coe_exp, Complex.exp_re, Complex.exp_im]

/-- The circle identity gives the identity matrix.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
@[simp] theorem sl2CircleRotation_one : sl2CircleRotation 1 = 1 := by
  simpa using sl2CircleRotation_exp 0

/-- The diagonal map is based at the actual identity.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
@[simp] theorem sl2Diagonal_zero : sl2Diagonal 0 = 1 := by
  apply Subtype.ext
  rw [sl2Diagonal_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The unipotent map is based at the actual identity.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
@[simp] theorem sl2Unipotent_zero : sl2Unipotent 0 = 1 := by
  exact Matrix.SpecialLinearGroup.transvection_coeff_zero _

/-- The circle rotation is continuous in the original matrix topology.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
theorem continuous_sl2CircleRotation : Continuous sl2CircleRotation := by
  apply continuous_induced_rng.mpr
  change Continuous (fun z : Circle ↦
    (!![(z : ℂ).re, (z : ℂ).im; -(z : ℂ).im, (z : ℂ).re] : Matrix (Fin 2) (Fin 2) ℝ))
  fun_prop

/-- The positive diagonal map is continuous in the original matrix topology.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
theorem continuous_sl2Diagonal : Continuous sl2Diagonal := by
  apply continuous_induced_rng.mpr
  change Continuous (fun t : ℝ ↦ (sl2Diagonal t : Matrix (Fin 2) (Fin 2) ℝ))
  simp_rw [sl2Diagonal_matrix]
  fun_prop

/-- The upper unipotent map is continuous in the original matrix topology.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
theorem continuous_sl2Unipotent : Continuous sl2Unipotent := by
  apply continuous_induced_rng.mpr
  change Continuous (fun x : ℝ ↦ (sl2Unipotent x : Matrix (Fin 2) (Fin 2) ℝ))
  simp_rw [sl2Unipotent_matrix]
  fun_prop

theorem sl2_first_column_sq_pos (g : RealCoveringGroup.RealSL 2) :
    0 < (g 0 0) ^ 2 + (g 1 0) ^ 2 := by
  have hd := g.property
  rw [Matrix.det_fin_two] at hd
  by_contra hn
  have ha : g 0 0 = 0 := by nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 1 0)]
  have hc : g 1 0 = 0 := by nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 1 0)]
  simp [ha, hc] at hd

/-- The Iwasawa radius is the length of the actual first matrix column.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
def sl2IwasawaRadius (g : RealCoveringGroup.RealSL 2) : ℝ :=
  Real.sqrt ((g 0 0) ^ 2 + (g 1 0) ^ 2)

/-- The determinant equation makes the first-column radius strictly positive.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
theorem sl2IwasawaRadius_pos (g : RealCoveringGroup.RealSL 2) : 0 < sl2IwasawaRadius g :=
  Real.sqrt_pos.mpr (sl2_first_column_sq_pos g)

/-- The Iwasawa circle coordinate is `a/r - i c/r` for the actual first
column `[a,c]` and its positive radius `r`.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
def sl2IwasawaAngle (g : RealCoveringGroup.RealSL 2) : Circle :=
  ⟨((g 0 0 / sl2IwasawaRadius g : ℝ) : ℂ) -
    Complex.I * ((g 1 0 / sl2IwasawaRadius g : ℝ) : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [Complex.norm_def]
    have hr0 := (sl2IwasawaRadius_pos g).ne'
    have hr2 : sl2IwasawaRadius g ^ 2 = (g 0 0) ^ 2 + (g 1 0) ^ 2 :=
      Real.sq_sqrt (le_of_lt (sl2_first_column_sq_pos g))
    have hn : (g 0 0 / sl2IwasawaRadius g) ^ 2 + (g 1 0 / sl2IwasawaRadius g) ^ 2 = 1 := by
      field_simp [hr0]
      nlinarith [hr2]
    simp [Complex.normSq_apply, ← sq, hn]⟩

/-- The Iwasawa real diagonal coordinate is the logarithm of the positive radius.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
def sl2IwasawaLogRadius (g : RealCoveringGroup.RealSL 2) : ℝ := Real.log (sl2IwasawaRadius g)

/-- The Iwasawa upper unipotent coordinate is `(ab+cd)/(a²+c²)`.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
def sl2IwasawaUnipotentParameter (g : RealCoveringGroup.RealSL 2) : ℝ :=
  (g 0 0 * g 0 1 + g 1 0 * g 1 1) / ((g 0 0) ^ 2 + (g 1 0) ^ 2)

private theorem continuous_entry (i j : Fin 2) :
    Continuous (fun g : RealCoveringGroup.RealSL 2 ↦ g i j) := by fun_prop

/-- The first-column radius is continuous.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
theorem continuous_sl2IwasawaRadius : Continuous sl2IwasawaRadius := by
  unfold sl2IwasawaRadius
  fun_prop

/-- The normalized circle coordinate is continuous, since the radius never vanishes.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
theorem continuous_sl2IwasawaAngle : Continuous sl2IwasawaAngle := by
  apply continuous_induced_rng.mpr
  change Continuous (fun g : RealCoveringGroup.RealSL 2 ↦
    ((g 0 0 / sl2IwasawaRadius g : ℝ) : ℂ) -
      Complex.I * ((g 1 0 / sl2IwasawaRadius g : ℝ) : ℂ))
  have ha := (continuous_entry 0 0).div continuous_sl2IwasawaRadius
    (fun g ↦ (sl2IwasawaRadius_pos g).ne')
  have hc := (continuous_entry 1 0).div continuous_sl2IwasawaRadius
    (fun g ↦ (sl2IwasawaRadius_pos g).ne')
  exact (Complex.continuous_ofReal.comp ha).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp hc))

/-- The logarithmic radius is continuous on the positive radius range.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
theorem continuous_sl2IwasawaLogRadius : Continuous sl2IwasawaLogRadius :=
  continuous_sl2IwasawaRadius.log (fun g ↦ (sl2IwasawaRadius_pos g).ne')

/-- The upper unipotent coordinate is continuous, since the squared radius never vanishes.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
theorem continuous_sl2IwasawaUnipotentParameter : Continuous sl2IwasawaUnipotentParameter := by
  exact ((continuous_entry 0 0).mul (continuous_entry 0 1) |>.add
    ((continuous_entry 1 0).mul (continuous_entry 1 1))).div
    (((continuous_entry 0 0).pow 2).add ((continuous_entry 1 0).pow 2))
    (fun g ↦ (sl2_first_column_sq_pos g).ne')

/-- The radius coordinate of the identity is one.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
@[simp] theorem sl2IwasawaRadius_one : sl2IwasawaRadius 1 = 1 := by norm_num [sl2IwasawaRadius]

/-- The circle coordinate of the identity is the circle identity.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
@[simp] theorem sl2IwasawaAngle_one : sl2IwasawaAngle 1 = 1 := by
  apply Circle.ext
  norm_num [sl2IwasawaAngle]

/-- The logarithmic radius coordinate of the identity is zero.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
@[simp] theorem sl2IwasawaLogRadius_one : sl2IwasawaLogRadius 1 = 0 := by
  simp [sl2IwasawaLogRadius]

/-- The upper unipotent coordinate of the identity is zero.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
@[simp] theorem sl2IwasawaUnipotentParameter_one : sl2IwasawaUnipotentParameter 1 = 0 := by
  norm_num [sl2IwasawaUnipotentParameter]

/-- Every actual determinant-one real matrix is the product of its explicit
circle, positive diagonal, and upper unipotent factors.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
theorem sl2_iwasawa_decomposition (g : RealCoveringGroup.RealSL 2) :
    g = sl2CircleRotation (sl2IwasawaAngle g) * sl2Diagonal (sl2IwasawaLogRadius g) *
      sl2Unipotent (sl2IwasawaUnipotentParameter g) := by
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  let r := sl2IwasawaRadius g
  let D := a ^ 2 + c ^ 2
  let x := sl2IwasawaUnipotentParameter g
  have hr : 0 < r := sl2IwasawaRadius_pos g
  have hr0 : r ≠ 0 := hr.ne'
  have hD0 : D ≠ 0 := (sl2_first_column_sq_pos g).ne'
  have hr2 : r * r = D := Real.mul_self_sqrt (le_of_lt (sl2_first_column_sq_pos g))
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  have hb : a * x - c / D = b := by
    change a * ((a * b + c * d) / D) - c / D = b
    rw [← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hD0).mpr
    dsimp only [D]
    linear_combination c * hd
  have hdc : c * x + a / D = d := by
    change c * ((a * b + c * d) / D) + a / D = d
    rw [← mul_div_assoc, ← add_div]
    apply (div_eq_iff hD0).mpr
    dsimp only [D]
    linear_combination -a * hd
  have hrinv : r⁻¹ * r⁻¹ = D⁻¹ := by rw [← mul_inv, hr2]
  have hcoefc : (-c / r) * r⁻¹ = -c / D := by
    simp only [div_eq_mul_inv]
    rw [mul_assoc, hrinv]
  have hcoefa : (a / r) * r⁻¹ = a / D := by
    simp only [div_eq_mul_inv]
    rw [mul_assoc, hrinv]
  have hexp : Real.exp (sl2IwasawaLogRadius g) = r := Real.exp_log hr
  have hzre : (sl2IwasawaAngle g : ℂ).re = a / r := by simp [sl2IwasawaAngle, a, r]
  have hzim : (sl2IwasawaAngle g : ℂ).im = -c / r := by simp [sl2IwasawaAngle, c, r, neg_div]
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, sl2Diagonal_matrix, sl2Unipotent_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2CircleRotation, Matrix.mul_apply, Fin.sum_univ_two, hzre, hzim,
      Real.exp_neg, hexp, div_mul_cancel₀ _ hr0, hcoefc, hcoefa]
  all_goals first
    | rfl
    | (change b = a * x + -c / D; simpa only [sub_eq_add_neg, neg_div] using hb.symm)
    | (change d = c * x + a / D; exact hdc.symm)

end Langlands.RealCoveringGroups

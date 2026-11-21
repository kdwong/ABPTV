import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2DiagonalDifferential

/-!
# Multiplication of the positive diagonal matrices

Home entry: `unitary_shimura.compact_rotation_product_periods`.
-/

noncomputable section

open scoped Matrix

namespace Langlands.RealCoveringGroups


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The positive diagonal matrices form a one-parameter subgroup.

Blueprint: unitary_shimura.compact_rotation_product_periods
 -/
theorem sl2Diagonal_parameter_add (s t : ℝ) :
    sl2Diagonal (s + t) = sl2Diagonal s * sl2Diagonal t := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Diagonal, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.diag2_coe', Real.exp_add, mul_comm]


end Langlands.RealCoveringGroups

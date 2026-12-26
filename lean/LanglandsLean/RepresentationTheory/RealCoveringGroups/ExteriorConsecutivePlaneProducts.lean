import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum

/-! # Ordered products of the consecutive coordinate-plane pairs -/

noncomputable section

namespace Langlands.RealCoveringGroups

/-- The Hodge phase for the positive highest weight, in the matrix plane
convention with upper-right entry $\sin t$. -/
def typeDExteriorSpinHodgePhase (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k.choose 2 * Complex.I ^ k

theorem typeDExteriorSpinHodgePhase_ne_zero (k : ℕ) : typeDExteriorSpinHodgePhase k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ Complex.I_ne_zero)

end Langlands.RealCoveringGroups

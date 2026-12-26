import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The algebraic closure of the real numbers -/

namespace Langlands.RealCoveringGroups

local instance originalCompactComponentsAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

end Langlands.RealCoveringGroups

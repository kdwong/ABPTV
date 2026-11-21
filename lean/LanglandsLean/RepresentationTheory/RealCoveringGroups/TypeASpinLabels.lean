import Mathlib.Algebra.Ring.Parity

/-! # Half-spin labels and their change with degree -/

namespace Langlands.RealCoveringGroups

variable {n : ℕ}

/-- The inducing parameter records the sign of the half-spin
representation in even dimension. In odd dimension there is one parameter. -/
abbrev TypeASpinLabel (n : ℕ) := {b : Bool // b = true → Even (n + 1)}

/-- The sign at the last coordinate of the degree-`k` highest weight.
It is positive in odd dimension. In even dimension multiplication by
$(-1)^k$ changes the sign of the inducing half-spin representation. -/
def typeAPetiteLastNegative (b : TypeASpinLabel n) (k : ℕ) : Bool :=
  if Even (n + 1) then Bool.xor (decide (Odd k)) b.val else false

end Langlands.RealCoveringGroups

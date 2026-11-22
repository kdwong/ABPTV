import TauCeti.LinearAlgebra.BilinearForm.Isometry
import Mathlib.Algebra.Lie.Classical
import Mathlib.Tactic

/-! # The full split odd orthogonal group

The group is the existing isometry subgroup of the indicated real
bilinear form. It includes every component and both determinant signs.
Negating the form leaves the group unchanged. This belongs to task 12.
-/

noncomputable section

open Matrix LinearMap

namespace Langlands.RealCoveringGroups

/-- The standard real split symmetric form of signature (n+1,n).

Blueprint: unitary_shimura.orthogonal_spherical_bound
-/
def splitOddOrthogonalForm (n : ℕ) : LinearMap.BilinForm ℝ ((Fin (n + 1) ⊕ Fin n) → ℝ) :=
  Matrix.toBilin' (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin (n + 1)) (Fin n) ℝ)

/-- The full orthogonal group of the standard split form.

Blueprint: unitary_shimura.orthogonal_spherical_bound
-/
abbrev splitOddOrthogonalGroup (n : ℕ) := (splitOddOrthogonalForm n).isometryGroup

/-- Membership is exactly preservation of the original bilinear form. -/
theorem mem_splitOddOrthogonalGroup_iff (n : ℕ)
    (g : ((Fin (n + 1) ⊕ Fin n) → ℝ) ≃ₗ[ℝ] ((Fin (n + 1) ⊕ Fin n) → ℝ)) :
    g ∈ splitOddOrthogonalGroup n ↔
      ∀ x y, splitOddOrthogonalForm n (g x) (g y) = splitOddOrthogonalForm n x y :=
  LinearMap.BilinForm.mem_isometryGroup_iff

/-- Negating a real bilinear form does not change its full isometry group. -/
theorem isometryGroup_neg_eq
    {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V) :
    (-B).isometryGroup = B.isometryGroup := by
  ext g
  simp only [LinearMap.BilinForm.mem_isometryGroup_iff, LinearMap.neg_apply, neg_inj]

/-- The opposite-sign defining form gives the same full orthogonal
group. Its signature is (n,n+1), the convention in the question.

Blueprint: unitary_shimura.orthogonal_spherical_bound
-/
theorem splitOddOrthogonalGroup_opposite_signature (n : ℕ) :
    (-(splitOddOrthogonalForm n)).isometryGroup = splitOddOrthogonalGroup n :=
  isometryGroup_neg_eq _

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.isometryGroup_neg_eq
#print axioms Langlands.RealCoveringGroups.splitOddOrthogonalGroup_opposite_signature

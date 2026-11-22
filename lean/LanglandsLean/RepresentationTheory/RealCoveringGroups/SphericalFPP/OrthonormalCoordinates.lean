import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Orthonormal coordinates on an algebraic Hermitian space

The coordinates preserve the original Hermitian form, so the standard
matrix notion of nonnegativity is used without an assumption about root
lengths. This is a constituent of task 11 of the fixed inventory.
-/

noncomputable section

open Matrix Module
open scoped InnerProductSpace

namespace Langlands.RealCoveringGroups

/-- Every finite-dimensional algebraic positive Hermitian space has
coordinates identifying its form with the standard complex dot product. -/
theorem exists_orthonormal_coordinate_equiv
    {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (c : InnerProductSpace.Core ℂ E) :
    ∃ e : (Fin (Module.finrank ℂ E) → ℂ) ≃ₗ[ℂ] E,
      ∀ x y, c.inner (e x) (e y) = star x ⬝ᵥ y := by
  let : NormedAddCommGroup E := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ E := InnerProductSpace.ofCore c.toCore
  let b := stdOrthonormalBasis ℂ E
  let e := b.toBasis.equivFun.symm
  refine ⟨e, ?_⟩
  intro x y
  change ⟪e x, e y⟫_ℂ = _
  have hx : e x = ∑ i, x i • b i := by
    exact b.toBasis.equivFun_symm_apply x
  have hy : e y = ∑ i, y i • b i := by
    exact b.toBasis.equivFun_symm_apply y
  rw [hx, hy]
  simpa [dotProduct] using b.orthonormal.inner_sum x y Finset.univ

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_orthonormal_coordinate_equiv

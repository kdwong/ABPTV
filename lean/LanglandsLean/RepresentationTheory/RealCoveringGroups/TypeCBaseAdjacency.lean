import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylRepresentations
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-! # Adjacent roots in the ordered symplectic base -/

namespace Langlands.RealCoveringGroups

/-- An adjacent pair in a base with the standard type C Cartan matrix has
consecutive coordinate indices.

Blueprint: unitary_shimura.symplectic_matrix_root_system
-/
theorem typeC_adjacent_indices_consecutive
    {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    {P : RootPairing ι ℝ M N} [P.IsCrystallographic]
    {n : ℕ} {b : P.Base} (s : b.support ≃ Fin n)
    (hs : ∀ i j, b.cartanMatrix i j = CartanMatrix.C n (s i) (s j))
    (i j : b.support) (hij : AreAdjacentRoots P i j) :
    ((s i : Fin n) : ℕ) + 1 = (s j : Fin n) ∨ ((s j : Fin n) : ℕ) + 1 = (s i : Fin n) := by
  have hne : i ≠ j := by
    intro h
    subst j
    have h01 : (0 : Fin 2) = 1 := hij.1.injective (by rfl)
    exact (by decide : (0 : Fin 2) ≠ 1) h01
  have hc : b.cartanMatrix i j ≠ 0 := by
    intro h
    apply hij.2
    rw [← b.algebraMap_cartanMatrixIn_apply ℤ, ← RootPairing.Base.cartanMatrix, h, map_zero]
  rw [hs i j, CartanMatrix.C, Matrix.of_apply, if_neg (fun h ↦ hne (s.injective h))] at hc
  by_contra h
  exact hc (by
    rw [if_neg (fun h' ↦ h (Or.inl h')), if_neg (fun h' ↦ h (Or.inr h'))])

end Langlands.RealCoveringGroups

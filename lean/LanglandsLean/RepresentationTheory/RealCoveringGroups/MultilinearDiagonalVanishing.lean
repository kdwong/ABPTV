import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymmetricPowerPolarization
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation

/-! # Diagonal vanishing away from a hyperplane

A multilinear form whose diagonal evaluation is annihilated by a nonzero
linear functional has identically zero diagonal evaluation. Restriction
to an affine line reduces the assertion to the fact that the polynomial
ring over the complex numbers is an integral domain.
This is a supporting lemma for restriction of invariant Cartan forms.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- If multiplication by a nonzero linear functional annihilates all
diagonal evaluations of a multilinear form, all those evaluations vanish. -/
theorem multilinear_diagonal_eq_zero_of_linear_mul_eq_zero
    {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : MultilinearMap ℂ (fun _ : Fin n ↦ V) ℂ)
    (α : V →ₗ[ℂ] ℂ) (hα : α ≠ 0)
    (h : ∀ x, α x * B (fun _ ↦ x) = 0) :
    ∀ x, B (fun _ ↦ x) = 0 := by
  classical
  have hy : ∃ y, α y ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hα (LinearMap.ext hn)
  obtain ⟨y, hy⟩ := hy
  intro x
  let w : Fin 2 → V := ![x, y]
  let c : Fin 2 → Polynomial ℂ := ![1, Polynomial.X]
  let p : Polynomial ℂ := ∑ a : Fin n → Fin 2,
    Polynomial.C (B (w ∘ a)) * ∏ i, c (a i)
  have heval (t : ℂ) : (Polynomial.aeval t) p = B (fun _ ↦ x + t • y) := by
    have hxy : (fun _ : Fin n ↦ x + t • y) =
        fun _ ↦ ∑ j : Fin 2, ((Polynomial.aeval t) (c j)) • w j := by
      funext i
      simp [w, c, Fin.sum_univ_succ]
    change (Polynomial.aeval t) (∑ a : Fin n → Fin 2,
      Polynomial.C (B (w ∘ a)) * ∏ i, c (a i)) = _
    rw [map_sum, hxy, B.map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_mul, Polynomial.aeval_C, map_prod, B.map_smul_univ, smul_eq_mul]
    exact mul_comm _ _
  let q : Polynomial ℂ := Polynomial.C (α x) + Polynomial.C (α y) * Polynomial.X
  have hq : q ≠ 0 := by
    intro hq
    have hc := congrArg (fun r : Polynomial ℂ ↦ r.coeff 1) hq
    exact hy (by simpa [q] using hc)
  have hqp : q * p = 0 := by
    apply Polynomial.funext
    intro t
    change (Polynomial.aeval t) (q * p) = (Polynomial.aeval t) 0
    rw [map_mul, map_zero, heval]
    have heq : (Polynomial.aeval t) q = α (x + t • y) := by
      change (Polynomial.aeval t)
        (Polynomial.C (α x) + Polynomial.C (α y) * Polynomial.X) = _
      rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C,
        Polynomial.aeval_X, map_add, map_smul, smul_eq_mul]
      exact congrArg (fun z : ℂ ↦ α x + z) (mul_comm (α y) t)
    rw [heq]
    exact h (x + t • y)
  have hp : p = 0 := (mul_eq_zero.mp hqp).resolve_left hq
  have hz := congrArg (fun r : Polynomial ℂ ↦ (Polynomial.aeval (0 : ℂ)) r) hp
  rw [heval, map_zero] at hz
  simpa only [zero_smul, add_zero] using hz

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.multilinear_diagonal_eq_zero_of_linear_mul_eq_zero

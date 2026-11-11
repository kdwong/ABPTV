import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Complex.Basic

/-!
# Polynomial cyclic coefficients of the original affine action generators

Lift the actual generators to polynomials in the original endomorphism
algebra. Evaluation at the central scalar z times its identity preserves
products. The original vector and scalar functional then give a complex
polynomial for every actual element of the common free algebra.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- An actual affine parameter formula for every action generator gives
polynomial dependence of every original normalized cyclic coefficient.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_polynomial_cyclic_coefficient_of_affine_generators
    {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (operators : ℂ → ι → Module.End ℂ V) (A B : ι → Module.End ℂ V)
    (haffine : ∀ (z : ℂ) (i : ι), operators z i = A i + z • B i)
    (r : FreeAlgebra ℂ ι) (v : V) (l : V →ₗ[ℂ] ℂ) :
    ∃ p : Polynomial ℂ, ∀ z : ℂ,
      l (FreeAlgebra.lift ℂ (operators z) r v) = p.eval z := by
  classical
  let D := Module.End ℂ V
  let P : FreeAlgebra ℂ ι →ₐ[ℂ] Polynomial D := FreeAlgebra.lift ℂ
    (fun i ↦ Polynomial.C (A i) + Polynomial.C (B i) * Polynomial.X)
  have hcentral (z : ℂ) (T : D) : Commute T (z • (1 : D)) := by
    simp only [Algebra.smul_def, mul_one]
    exact (Algebra.commutes z T).symm
  have hspec (a : FreeAlgebra ℂ ι) : ∀ z : ℂ,
      FreeAlgebra.lift ℂ (operators z) a =
        (P a).eval₂ (RingHom.id D) (z • (1 : D)) := by
    induction a using FreeAlgebra.induction with
    | grade0 c =>
        intro z
        rw [AlgHom.commutes, AlgHom.commutes]
        change algebraMap ℂ D c =
          (Polynomial.C (algebraMap ℂ D c)).eval₂ (RingHom.id D) (z • (1 : D))
        rw [Polynomial.eval₂_C, RingHom.id_apply]
    | grade1 i =>
        intro z
        rw [FreeAlgebra.lift_ι_apply, haffine]
        simp only [P, FreeAlgebra.lift_ι_apply]
        change A i + z • B i =
          (Polynomial.C (A i) + Polynomial.C (B i) * Polynomial.X).eval₂
            (RingHom.id D) (z • (1 : D))
        rw [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul_X,
          Polynomial.eval₂_C, RingHom.id_apply, RingHom.id_apply,
          mul_smul_comm, mul_one]
    | mul a b ha hb =>
        intro z
        rw [map_mul, map_mul,
          Polynomial.eval₂_mul_noncomm _ _ (fun k ↦ hcentral z ((P b).coeff k)),
          ha z, hb z]
    | add a b ha hb =>
        intro z
        rw [map_add, map_add, Polynomial.eval₂_add, ha z, hb z]
  let Q := P r
  let p : Polynomial ℂ := ∑ n ∈ Q.support, Polynomial.monomial n (l (Q.coeff n v))
  refine ⟨p, ?_⟩
  intro z
  rw [hspec r z]
  change l (Q.eval₂ (RingHom.id D) (z • (1 : D)) v) = p.eval z
  calc
    l (Q.eval₂ (RingHom.id D) (z • (1 : D)) v) =
        ∑ n ∈ Q.support, z ^ n * l (Q.coeff n v) := by
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      simp only [RingHom.id_apply]
      change l ((∑ n ∈ Q.support,
        (Q.coeff n : Module.End ℂ V) * (z • (1 : Module.End ℂ V)) ^ n) v) = _
      rw [LinearMap.sum_apply, map_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [smul_pow, one_pow, mul_smul_comm, mul_one,
        LinearMap.smul_apply, map_smul, smul_eq_mul]
    _ = p.eval z := by
      simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      apply Finset.sum_congr rfl
      intro n hn
      exact mul_comm _ _

end Langlands.RealCoveringGroups

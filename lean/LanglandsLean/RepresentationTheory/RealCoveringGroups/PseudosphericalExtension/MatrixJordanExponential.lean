import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedMatrixRepresentation
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.Analysis.Complex.Polynomial.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.SplitTorusTrace

/-!
# Matrix Jordan decomposition and algebraic exponential membership

## Knowledge base

The geometric prerequisites of Proposition 5.2.
-/

section

noncomputable section

open Polynomial

namespace Langlands.RealCoveringGroups

private def exponentialPolynomial (ν : ℂ) (p : ℂ[X]) (z : ℂ) : ℂ :=
  p.eval z * Complex.exp (ν * z)

private def shiftedDerivative (c : ℂ) (p : ℂ[X]) : ℂ[X] :=
  p.derivative + C c * p

private theorem hasDerivAt_exponentialPolynomial (ν : ℂ) (p : ℂ[X]) (z : ℂ) :
    HasDerivAt (exponentialPolynomial ν p)
      (exponentialPolynomial ν (shiftedDerivative ν p) z) z := by
  have he : HasDerivAt (fun w : ℂ ↦ Complex.exp (ν * w))
      (Complex.exp (ν * z) * ν) z := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id z).const_mul ν).cexp
  have hcoeff : exponentialPolynomial ν (shiftedDerivative ν p) z =
      p.derivative.eval z * Complex.exp (ν * z) + p.eval z * (Complex.exp (ν * z) * ν) := by
    simp only [exponentialPolynomial, shiftedDerivative, eval_add, eval_mul, eval_C]
    ring
  rw [hcoeff]
  exact (p.hasDerivAt z).mul he

private theorem shiftedDerivative_sub_apply (ν μ : ℂ) (p : ℂ[X]) (z : ℂ) :
    exponentialPolynomial ν (shiftedDerivative (ν - μ) p) z =
      deriv (exponentialPolynomial ν p) z - μ * exponentialPolynomial ν p z := by
  rw [(hasDerivAt_exponentialPolynomial ν p z).deriv]
  simp only [exponentialPolynomial, shiftedDerivative, eval_add, eval_mul, eval_C]
  ring

private theorem shiftedDerivative_injective {c : ℂ} (hc : c ≠ 0) :
    Function.Injective (shiftedDerivative c) := by
  have hz (p : ℂ[X]) (hp : shiftedDerivative c p = 0) : p = 0 := by
    by_contra hne
    have h := congrArg (fun f : ℂ[X] ↦ f.coeff p.natDegree) hp
    have hcoeff : p.coeff (p.natDegree + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [shiftedDerivative, coeff_add, coeff_derivative, coeff_C_mul, hcoeff,
      zero_mul, zero_add, coeff_zero] at h
    exact hne (by
      have h' : p.leadingCoeff = 0 := (mul_eq_zero.mp h).resolve_left hc
      exact leadingCoeff_eq_zero.mp h')
  intro p q h
  apply sub_eq_zero.mp
  apply hz
  change (p - q).derivative + C c * (p - q) = 0
  rw [derivative_sub, mul_sub]
  have h' : p.derivative + C c * p - (q.derivative + C c * q) = 0 := sub_eq_zero.mpr h
  rw [← h']
  abel

private theorem sum_shiftedDerivative_eq_zero
    {ι : Type*} (s : Finset ι) (ν : ι → ℂ) (μ : ℂ) (p : ι → ℂ[X])
    (h : ∀ z, ∑ i ∈ s, exponentialPolynomial (ν i) (p i) z = 0) :
    ∀ z, ∑ i ∈ s, exponentialPolynomial (ν i) (shiftedDerivative (ν i - μ) (p i)) z = 0 := by
  intro z
  simp only [shiftedDerivative_sub_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, h z,
    mul_zero, sub_zero]
  rw [← deriv_fun_sum (fun i _ ↦ (hasDerivAt_exponentialPolynomial (ν i) (p i) z).differentiableAt)]
  rw [funext h, deriv_const]

private theorem sum_iterate_shiftedDerivative_eq_zero
    {ι : Type*} (s : Finset ι) (ν : ι → ℂ) (μ : ℂ) (p : ι → ℂ[X])
    (h : ∀ z, ∑ i ∈ s, exponentialPolynomial (ν i) (p i) z = 0) (n : ℕ) :
    ∀ z, ∑ i ∈ s, exponentialPolynomial (ν i) ((shiftedDerivative (ν i - μ))^[n] (p i)) z = 0 := by
  induction n with
  | zero => simpa only [Function.iterate_zero_apply] using h
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using sum_shiftedDerivative_eq_zero s ν μ
      (fun i ↦ (shiftedDerivative (ν i - μ))^[n] (p i)) ih

/-- Exponentials with distinct complex exponents are linearly independent
over the ring of complex polynomials. -/
theorem polynomial_eq_zero_of_sum_exponentialPolynomial_eq_zero
    {ι : Type*} (s : Finset ι) (ν : ι → ℂ) (hν : Function.Injective ν) (p : ι → ℂ[X])
    (h : ∀ z : ℂ, ∑ i ∈ s, (p i).eval z * Complex.exp (ν i * z) = 0) :
    ∀ i ∈ s, p i = 0 := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert j s hj ih =>
    let n := (p j).natDegree + 1
    let q (i : ι) := (shiftedDerivative (ν i - ν j))^[n] (p i)
    have hq := sum_iterate_shiftedDerivative_eq_zero (insert j s) ν (ν j) p h n
    have hqj : q j = 0 := by
      have he : shiftedDerivative (ν j - ν j) = derivative := by
        funext f
        simp [shiftedDerivative]
      change (shiftedDerivative (ν j - ν j))^[n] (p j) = 0
      rw [he]
      exact iterate_derivative_eq_zero (Nat.lt_succ_self (p j).natDegree)
    have hsum : ∀ z : ℂ, ∑ i ∈ s, (q i).eval z * Complex.exp (ν i * z) = 0 := by
      intro z
      have hz := hq z
      change ∑ i ∈ insert j s, exponentialPolynomial (ν i) (q i) z = 0 at hz
      rw [Finset.sum_insert hj, hqj] at hz
      simpa [exponentialPolynomial] using hz
    have hrest (i : ι) (hi : i ∈ s) : p i = 0 := by
      have hne : ν i - ν j ≠ 0 := sub_ne_zero.mpr (fun he ↦ hj (hν he ▸ hi))
      have h0 : (shiftedDerivative (ν i - ν j))^[n] 0 = 0 := by
        apply Function.iterate_fixed
        simp [shiftedDerivative]
      apply ((shiftedDerivative_injective hne).iterate n)
      exact (ih q hsum i hi).trans h0.symm
    have hpj : p j = 0 := by
      apply Polynomial.funext
      intro z
      have he := h z
      rw [Finset.sum_insert hj, Finset.sum_eq_zero (fun i hi ↦ by rw [hrest i hi, eval_zero, zero_mul]),
        add_zero] at he
      rw [eval_zero]
      exact (mul_eq_zero.mp he).resolve_right (Complex.exp_ne_zero _)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hpj
    · exact hrest i hi

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open Polynomial

namespace Langlands.RealCoveringGroups

private def exponentialExponent (t : ℂ) : Multiplicative ℂ →* ℂ where
  toFun ν := Complex.exp (ν.toAdd * t)
  map_one' := by change Complex.exp (0 * t) = 1; rw [zero_mul, Complex.exp_zero]
  map_mul' ν μ := by
    change Complex.exp ((ν.toAdd + μ.toAdd) * t) =
      Complex.exp (ν.toAdd * t) * Complex.exp (μ.toAdd * t)
    rw [add_mul, Complex.exp_add]

/-- A finite formal sum with polynomial coefficients and complex
exponents is evaluated at two parameters, the first in the
exponential and the second in the polynomial. -/
def bivariateExponentialPolynomialEval (t s : ℂ) :
    AddMonoidAlgebra ℂ[X] ℂ →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (evalRingHom s) (exponentialExponent t)
    (fun _ _ ↦ Commute.all _ _)

theorem bivariateExponentialPolynomialEval_single (t s ν : ℂ) (p : ℂ[X]) :
    bivariateExponentialPolynomialEval t s (AddMonoidAlgebra.single ν p) =
      p.eval s * Complex.exp (ν * t) := by
  rw [bivariateExponentialPolynomialEval, AddMonoidAlgebra.liftNCRingHom_single]
  rfl

theorem bivariateExponentialPolynomialEval_eq_sum (t s : ℂ)
    (a : AddMonoidAlgebra ℂ[X] ℂ) :
    bivariateExponentialPolynomialEval t s a =
      ∑ ν ∈ a.coeff.support, (a.coeff ν).eval s * Complex.exp (ν * t) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a]
  simp only [Finsupp.sum, map_sum, bivariateExponentialPolynomialEval_single]

/-- If a finite bivariate exponential polynomial vanishes on the
diagonal, every polynomial coefficient vanishes. -/
theorem bivariateExponentialPolynomial_eq_zero_of_diagonal
    (a : AddMonoidAlgebra ℂ[X] ℂ)
    (h : ∀ t : ℂ, bivariateExponentialPolynomialEval t t a = 0) : a = 0 := by
  have hz := polynomial_eq_zero_of_sum_exponentialPolynomial_eq_zero
    a.coeff.support id Function.injective_id a.coeff (by
      intro t
      simpa only [bivariateExponentialPolynomialEval_eq_sum, id_eq] using h t)
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro ν
  by_cases hν : ν ∈ a.coeff.support
  · simpa only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using hz ν hν
  · simpa only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using Finsupp.notMem_support_iff.mp hν

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open Polynomial
open scoped Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

set_option backward.isDefEq.respectTransparency false in
/-- Each matrix entry of the exponential of a scalar multiple of a
nilpotent matrix is a polynomial in the scalar. -/
theorem exists_polynomial_eval_eq_nilpotentMatrixExp_entry
    (N : M) (hN : IsNilpotent N) (i j : Fin n) :
    ∃ p : ℂ[X], ∀ z : ℂ, p.eval z = NormedSpace.exp (z • N) i j := by
  obtain ⟨d, hd⟩ := hN
  let p : ℂ[X] := ∑ k ∈ Finset.range d,
    C (((k.factorial : ℂ)⁻¹) * (N ^ k) i j) * X ^ k
  refine ⟨p, fun z ↦ ?_⟩
  have hz (k : ℕ) (hk : k ∉ Finset.range d) : N ^ k = 0 := by
    have hle : d ≤ k := Nat.le_of_not_gt (fun h ↦ hk (Finset.mem_range.mpr h))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [pow_add, hd, zero_mul]
  rw [NormedSpace.exp_eq_tsum ℂ]
  change p.eval z = ((∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • (z • N) ^ k) : M) i j
  rw [tsum_eq_sum (s := Finset.range d) (fun k hk ↦ by
    rw [_root_.smul_pow, hz k hk, smul_zero, smul_zero])]
  simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    Matrix.sum_apply, _root_.smul_pow, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- When the first matrix is diagonalizable and the second is nilpotent,
each entry of the product of their exponentials is an exponential
polynomial in the two respective parameters. -/
theorem exists_bivariateExponentialPolynomial_eval_eq_matrixExp_mul_entry
    (S N : M) (hN : IsNilpotent N) (P : Mˣ) (ν : Fin n → ℂ)
    (hS : S = (P : M) * Matrix.diagonal ν * ((P⁻¹ : Mˣ) : M)) (i j : Fin n) :
    ∃ a : AddMonoidAlgebra ℂ[X] ℂ, ∀ t s : ℂ,
      bivariateExponentialPolynomialEval t s a =
        (NormedSpace.exp (t • S) * NormedSpace.exp (s • N)) i j := by
  classical
  choose p hp using exists_polynomial_eval_eq_nilpotentMatrixExp_entry N hN
  let q (k : Fin n) : ℂ[X] := ∑ l, C (((P⁻¹ : Mˣ) : M) k l) * p l j
  have hq (k : Fin n) (s : ℂ) :
      (q k).eval s = (((P⁻¹ : Mˣ) : M) * NormedSpace.exp (s • N)) k j := by
    simp only [q, eval_finsetSum, eval_mul, eval_C, hp, Matrix.mul_apply]
  let a : AddMonoidAlgebra ℂ[X] ℂ :=
    ∑ k, AddMonoidAlgebra.single (ν k) (C ((P : M) i k) * q k)
  refine ⟨a, fun t s ↦ ?_⟩
  have hexp : NormedSpace.exp (t • S) = (P : M) *
      Matrix.diagonal (fun k ↦ Complex.exp (ν k * t)) * ((P⁻¹ : Mˣ) : M) := by
    rw [hS, ← Matrix.smul_mul t ((P : M) * Matrix.diagonal ν) ((P⁻¹ : Mˣ) : M),
      ← Matrix.mul_smul (P : M) t (Matrix.diagonal ν), Matrix.exp_units_conj,
      ← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
    simp [Complex.exp_eq_exp_ℂ, mul_comm]
  rw [hexp, mul_assoc, Matrix.mul_apply]
  simp only [a, map_sum, bivariateExponentialPolynomialEval_single, eval_mul, eval_C,
    hq, Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro k _
  ring

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "RR" => CommRingCat.of ℝ
local notation "C₀" => CommRingCat.of ℂ

private def matrixExponentialUnit (A : M) (z : ℂ) : Mˣ where
  val := NormedSpace.exp (z • A)
  inv := NormedSpace.exp (-(z • A))
  val_inv := by
    calc
      _ = NormedSpace.exp ((z • A) + -(z • A)) :=
        (NormedSpace.exp_add_of_commute (Commute.refl (z • A)).neg_right).symm
      _ = _ := by rw [add_neg_cancel, NormedSpace.exp_zero]
  inv_val := by
    calc
      _ = NormedSpace.exp (-(z • A) + (z • A)) :=
        (NormedSpace.exp_add_of_commute (Commute.refl (z • A)).neg_left).symm
      _ = _ := by rw [neg_add_cancel, NormedSpace.exp_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
private theorem matrixExponentialProduct_eval_bivariate
    (S N : M) (hN : IsNilpotent N) (hSN : Commute S N) (P : Mˣ) (ν : Fin n → ℂ)
    (hS : S = (P : M) * Matrix.diagonal ν * ((P⁻¹ : Mˣ) : M))
    (a : GeneralLinear.coordinateHopfAlgebra ℝ n) :
    ∃ q : AddMonoidAlgebra ℂ[X] ℂ, ∀ t s : ℂ,
      bivariateExponentialPolynomialEval t s q =
        (GeneralLinear.generalLinearToPoint (R := ℝ) n
          (matrixExponentialUnit S t * matrixExponentialUnit N s)).ofConv a := by
  let H := GeneralLinear.coordinateHopfAlgebra ℝ n
  let F (t s : ℂ) : H →ₐ[ℝ] ℂ :=
    (GeneralLinear.generalLinearToPoint (R := ℝ) n
      (matrixExponentialUnit S t * matrixExponentialUnit N s)).ofConv
  let W : Subalgebra ℝ H :=
    { carrier := {a | ∃ q : AddMonoidAlgebra ℂ[X] ℂ,
        ∀ t s : ℂ, bivariateExponentialPolynomialEval t s q = F t s a}
      add_mem' := by
        rintro a b ⟨p, hp⟩ ⟨q, hq⟩
        exact ⟨p + q, fun t s ↦ by rw [map_add, hp, hq, map_add]⟩
      mul_mem' := by
        rintro a b ⟨p, hp⟩ ⟨q, hq⟩
        exact ⟨p * q, fun t s ↦ by rw [map_mul, hp, hq, map_mul]⟩
      algebraMap_mem' := by
        intro r
        refine ⟨AddMonoidAlgebra.single 0 (C (r : ℂ)), fun t s ↦ ?_⟩
        rw [bivariateExponentialPolynomialEval_single, eval_C, zero_mul, Complex.exp_zero,
          mul_one, AlgHom.commutes]
        rfl }
  let x (i j : Fin n) : H := GeneralLinear.coordinateHopfAlgebraAlgEquiv ℝ n
    (GeneralLinear.coordinateRingMap ℝ n (MvPolynomial.X (i, j)))
  have hgen : Algebra.adjoin ℝ
      (Set.range (fun ij : Fin n × Fin n ↦ x ij.1 ij.2) ∪
        Set.range (fun ij : Fin n × Fin n ↦ HopfAlgebra.antipode ℝ (x ij.1 ij.2))) ≤ W := by
    apply Algebra.adjoin_le
    rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · obtain ⟨q, hq⟩ := exists_bivariateExponentialPolynomial_eval_eq_matrixExp_mul_entry
        S N hN P ν hS i j
      refine ⟨q, fun t s ↦ ?_⟩
      rw [hq]
      exact (GeneralLinear.generalLinearToPoint_apply (R := ℝ) n
        (matrixExponentialUnit S t * matrixExponentialUnit N s) i j).symm
    · have hS' : -S = (P : M) * Matrix.diagonal (fun i ↦ -ν i) * ((P⁻¹ : Mˣ) : M) := by
        rw [hS, ← Matrix.diagonal_neg ν, mul_neg, neg_mul]
      obtain ⟨q, hq⟩ := exists_bivariateExponentialPolynomial_eval_eq_matrixExp_mul_entry
        (-S) (-N) hN.neg P (fun i ↦ -ν i) hS' i j
      refine ⟨q, fun t s ↦ ?_⟩
      rw [hq]
      change (NormedSpace.exp (t • -S) * NormedSpace.exp (s • -N)) i j =
        (GeneralLinear.generalLinearToPoint (R := ℝ) n
          (matrixExponentialUnit S t * matrixExponentialUnit N s)).ofConv
            (HopfAlgebra.antipode ℝ (x i j))
      rw [← GeneralLinear.coe_inv_pointsMulEquiv_apply, GeneralLinear.pointsMulEquiv_apply,
        GeneralLinear.pointToGeneralLinear_generalLinearToPoint, mul_inv_rev, smul_neg, smul_neg]
      change _ =
        (NormedSpace.exp (-(s • N)) * NormedSpace.exp (-(t • S))) i j
      rw [((hSN.smul_left t).smul_right s).neg_left.neg_right.exp.eq]
  rw [show _ = ⊤ from GeneralLinear.adjoin_coordinateHopfAlgebra_X_union_antipode_X ℝ n] at hgen
  exact hgen (by trivial : a ∈ (⊤ : Subalgebra ℝ H))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- Let a commuting sum of a diagonalizable complex matrix and a nilpotent
matrix have its complex exponential line in a closed algebraic subgroup.
Then the complex exponential line of the diagonalizable summand also
lies in that subgroup. -/
theorem exists_complexPoint_of_semisimpleMatrixExponential
    (G : Grp (Over (Spec RR))) (i : G ⟶ GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion i.hom.hom.left]
    (S N : M) (hN : IsNilpotent N) (hSN : Commute S N) (P : Mˣ) (ν : Fin n → ℂ)
    (hS : S = (P : M) * Matrix.diagonal ν * ((P⁻¹ : Mˣ) : M))
    (h : ∀ t : ℂ, ∃ g : specOver ℝ ℂ ⟶ G.X,
      (GeneralLinear.schemePointsMulEquiv n ℂ (g ≫ i.hom.hom) : M) =
        NormedSpace.exp (t • (S + N))) :
    ∀ t : ℂ, ∃ g : specOver ℝ ℂ ⟶ G.X,
      (GeneralLinear.schemePointsMulEquiv n ℂ (g ≫ i.hom.hom) : M) = NormedSpace.exp (t • S) := by
  let D := GeneralLinear.groupScheme ℝ n
  let H := GeneralLinear.coordinateHopfAlgebra ℝ n
  let v (t s : ℂ) := GeneralLinear.generalLinearToPoint (R := ℝ) n
    (matrixExponentialUnit S t * matrixExponentialUnit N s)
  let Q (t s : ℂ) : specOver ℝ ℂ ⟶ D.X := GeneralLinear.groupSchemePointMulEquiv n ℂ (v t s)
  have hQ (t s : ℂ) :
      GeneralLinear.schemePointsMulEquiv n ℂ (Q t s) =
        matrixExponentialUnit S t * matrixExponentialUnit N s := by
    rw [show Q t s = GeneralLinear.groupSchemePointMulEquiv n ℂ (v t s) from rfl,
      GeneralLinear.schemePointsMulEquiv_groupSchemePointMulEquiv]
    exact GeneralLinear.pointToGeneralLinear_generalLinearToPoint n _
  let k : Spec (.of H) ⟶ D.X.left := eqToHom (GeneralLinear.groupScheme_X_left ℝ n).symm
  have hEval (a : Γ(D.X.left, ⊤)) (t s : ℂ) :
      (Scheme.ΓSpecIso C₀).hom ((Q t s).left.appTop a) =
        (v t s).ofConv ((Scheme.ΓSpecIso (.of H)).hom (k.appTop a)) := by
    rw [show (Q t s).left = Spec.map (CommRingCat.ofHom (v t s).ofConv) ≫ k from
      GeneralLinear.groupSchemePointMulEquiv_apply_left n ℂ (v t s), Scheme.Hom.comp_appTop]
    change ((Spec.map (CommRingCat.ofHom (v t s).ofConv)).appTop ≫
      (Scheme.ΓSpecIso C₀).hom) (k.appTop a) = _
    rw [Scheme.ΓSpecIso_naturality]
    rfl
  have hline (t : ℂ) : ∃ g : specOver ℝ ℂ ⟶ G.X, g ≫ i.hom.hom = Q t t := by
    obtain ⟨g, hg⟩ := h t
    refine ⟨g, (GeneralLinear.schemePointsMulEquiv n ℂ).injective (Units.ext ?_)⟩
    rw [hg, hQ, smul_add, NormedSpace.exp_add_of_commute ((hSN.smul_left t).smul_right t)]
    rfl
  let : IsAffine D.X.left := by
    change IsAffine (GeneralLinear.groupScheme ℝ n).X.left
    rw [GeneralLinear.groupScheme_X_left]
    infer_instance
  obtain ⟨hG, hi⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine i.hom.hom.left
  let : IsAffine G.X.left := hG
  intro t
  have hk : RingHom.ker i.hom.hom.left.appTop.hom ≤ RingHom.ker (Q t 0).left.appTop.hom := by
    intro a ha
    change i.hom.hom.left.appTop a = 0 at ha
    change (Q t 0).left.appTop a = 0
    apply (Scheme.ΓSpecIso C₀).commRingCatIsoToRingEquiv.injective
    rw [map_zero]
    refine (hEval a t 0).trans ?_
    obtain ⟨q, hq⟩ := matrixExponentialProduct_eval_bivariate S N hN hSN P ν hS
      ((Scheme.ΓSpecIso (.of H)).hom (k.appTop a))
    change (v t 0).ofConv ((Scheme.ΓSpecIso (.of H)).hom (k.appTop a)) = 0
    rw [← hq t 0]
    have hzero : q = 0 := bivariateExponentialPolynomial_eq_zero_of_diagonal q (by
      intro s
      refine (hq s s).trans ((hEval a s s).symm.trans ?_)
      obtain ⟨g, hg⟩ := hline s
      have hleft : g.left ≫ i.hom.hom.left = (Q s s).left := congrArg Over.Hom.left hg
      rw [← hleft, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ha, map_zero, map_zero])
    rw [hzero, map_zero]
  obtain ⟨g, hg⟩ := affine_factor_of_ker_le i.hom.hom.left hi (Q t 0).left hk
  let p : specOver ℝ ℂ ⟶ G.X := Over.homMk g (by
    change g ≫ G.X.hom = _
    rw [← i.hom.hom.w, ← Category.assoc, hg]
    exact (Q t 0).w)
  have hp : p ≫ i.hom.hom = Q t 0 := Over.OverMorphism.ext hg
  refine ⟨p, ?_⟩
  rw [hp, hQ]
  change NormedSpace.exp (t • S) * NormedSpace.exp ((0 : ℂ) • N) = _
  rw [zero_smul, NormedSpace.exp_zero, mul_one]

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open Polynomial Module.End
open scoped Matrix

namespace Langlands.RealCoveringGroups

/-- A basis of eigenvectors gives a semisimple endomorphism. -/
theorem isSemisimple_of_eigenbasis
    {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] (b : Module.Basis ι K V)
    (f : Module.End K V) (w : ι → K) (hw : ∀ i, f (b i) = w i • b i) :
    f.IsSemisimple := by
  classical
  let s : Finset K := Finset.univ.image w
  let p : K[X] := ∏ x ∈ s, (X - C x)
  have hp : p.Separable := separable_prod_X_sub_C_iff'.mpr (fun x _ y _ h ↦ h)
  apply isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
  apply b.ext
  intro i
  rw [aeval_apply_of_mem_apply_eq_smul (hw i), LinearMap.zero_apply]
  have he : p.eval (w i) = 0 := by
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_image_of_mem w (Finset.mem_univ i)) (sub_self _)
  rw [he, zero_smul]

/-- The eigenbasis of a matrix gives an invertible matrix conjugating
it to the corresponding diagonal matrix. -/
theorem exists_conj_eq_diagonal_of_matrix_eigenbasis
    {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K)
    (b : Module.Basis (Fin n) K (Fin n → K)) (w : Fin n → K)
    (h : ∀ i, A *ᵥ b i = w i • b i) :
    ∃ P : (Matrix (Fin n) (Fin n) K)ˣ,
      A = (P : Matrix (Fin n) (Fin n) K) * Matrix.diagonal w *
        ((P⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) := by
  let M := Matrix (Fin n) (Fin n) K
  let b₀ := Pi.basisFun K (Fin n)
  let Q : Mˣ := ⟨b.toMatrix b₀, b₀.toMatrix b, b.toMatrix_mul_toMatrix_flip b₀,
    b₀.toMatrix_mul_toMatrix_flip b⟩
  have hdiag : (Q : M) * A * ((Q⁻¹ : Mˣ) : M) = Matrix.diagonal w := by
    change b.toMatrix b₀ * A * b₀.toMatrix b = _
    have he : (Matrix.toLin b₀ b₀ A).toMatrix b₀ b₀ = A := LinearMap.toMatrix_toLin b₀ b₀ _
    rw [← he, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
    ext i j
    rw [LinearMap.toMatrix_apply]
    have he' : Matrix.toLin b₀ b₀ A (b j) = w j • b j := by
      rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
      exact h j
    rw [he', map_smul, Module.Basis.repr_self]
    by_cases hij : i = j
    · subst j
      simp
    · simp [Matrix.diagonal_apply_ne _ hij, Ne.symm hij]
  refine ⟨Q⁻¹, ?_⟩
  have hQ : ((Q⁻¹ : Mˣ) : M) * (Q : M) = 1 := Units.inv_mul Q
  rw [← hdiag, inv_inv]
  simp only [mul_assoc]
  rw [hQ, mul_one, ← mul_assoc ((Q⁻¹ : Mˣ) : M) (Q : M), hQ, one_mul]

set_option maxHeartbeats 1400000 in
/-- If two diagonal matrices are similar and all entries of one
diagonal are real, all entries of the other diagonal are real. -/
theorem exists_real_of_diagonal_conj_diagonal
    {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (ν : Fin n → ℂ) (w : Fin n → ℝ)
    (h : Matrix.diagonal ν = (P : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun j ↦ (w j : ℂ)) *
      ((P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ))
    (i : Fin n) : ∃ x : ℝ, ν i = (x : ℂ) := by
  let M := Matrix (Fin n) (Fin n) ℂ
  have hP : ((P⁻¹ : Mˣ) : M) * (P : M) = 1 := Units.inv_mul P
  have hP' : (P : M) * ((P⁻¹ : Mˣ) : M) = 1 := Units.mul_inv P
  have he : Matrix.diagonal ν * (P : M) = (P : M) * Matrix.diagonal (fun j ↦ (w j : ℂ)) := by
    rw [h, mul_assoc ((P : M) * _) _ _, hP, mul_one]
  have hn : ∃ j : Fin n, (P : M) i j ≠ 0 := by
    by_contra! hz
    have hii := congrArg (fun A : M ↦ A i i) hP'
    change ((P : M) * ((P⁻¹ : Mˣ) : M)) i i = (1 : M) i i at hii
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hii
    simp only [hz, zero_mul, Finset.sum_const_zero, zero_ne_one] at hii
  obtain ⟨j, hj⟩ := hn
  have hij := congrArg (fun A : M ↦ A i j) he
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
  refine ⟨w j, mul_right_cancel₀ hj ?_⟩
  simpa only [mul_comm (w j : ℂ) ((P : M) i j)] using hij

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open Module.End

namespace Langlands.RealCoveringGroups

/-- A commuting family of semisimple endomorphisms over an algebraically
closed field has a common eigenbasis. -/
theorem exists_basis_of_commuting_semisimple_family
    {K V ι : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : ι → Module.End K V) (hs : ∀ i, (f i).IsSemisimple)
    (hc : ∀ i j, Commute (f i) (f j)) :
    ∃ (b : Module.Basis (Fin (Module.finrank K V)) K V)
      (w : Fin (Module.finrank K V) → ι → K),
      ∀ i j, f j (b i) = w i j • b i := by
  classical
  let E (χ : ι → K) : Submodule K V := ⨅ j, (f j).maxGenEigenspace (χ j)
  have hmap (i j : ι) (ν : K) :
      Set.MapsTo (f i) ((f j).maxGenEigenspace ν) ((f j).maxGenEigenspace ν) :=
    mapsTo_maxGenEigenspace_of_comm (hc j i) ν
  have hspan : ⨆ χ, E χ = ⊤ := iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo f hmap
    (fun i ↦ ((hs i).iSup_maxGenEigenspace_eq_top_iff).mpr (hs i).iSup_eigenspace_eq_top)
  have hi : DirectSum.IsInternal E :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (independent_iInf_maxGenEigenspace_of_forall_mapsTo f hmap) hspan
  let c := hi.collectedBasis (fun χ ↦ Module.finBasis K (E χ))
  let e := c.indexEquiv (Module.finBasis K V)
  let b := c.reindex e
  refine ⟨b, fun i ↦ (e.symm i).1, fun i j ↦ ?_⟩
  have hb : b i ∈ E (e.symm i).1 := by
    simpa only [b, Module.Basis.reindex_apply] using
      hi.collectedBasis_mem (fun χ ↦ Module.finBasis K (E χ)) (e.symm i)
  have hm := (iInf_le (fun l ↦ (f l).maxGenEigenspace ((e.symm i).1 l)) j) hb
  rw [(hs j).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at hm
  exact mem_eigenspace_iff.mp hm

open scoped Matrix

/-- One change of basis diagonalizes a commuting family of matrices whose
associated linear endomorphisms are semisimple over the ground field. -/
theorem exists_diagonal_conjugation_of_commuting_semisimple_family
    {K ι : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (f : ι → Matrix (Fin n) (Fin n) K)
    (hs : ∀ i, Module.End.IsSemisimple (Matrix.toLin' (f i)))
    (hc : ∀ i j, Commute (f i) (f j)) :
    ∃ (Q : (Matrix (Fin n) (Fin n) K)ˣ) (w : Fin n → ι → K),
      ∀ j, (Q : Matrix (Fin n) (Fin n) K) * f j *
        ((Q⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) =
        Matrix.diagonal (fun i ↦ w i j) := by
  let V := Fin n → K
  let b₀ := Pi.basisFun K (Fin n)
  let F := Matrix.toLinAlgEquiv b₀
  have hF (j : ι) : Module.End.IsSemisimple (F (f j)) := by
    exact hs j
  obtain ⟨c, v, hcv⟩ := exists_basis_of_commuting_semisimple_family (fun j ↦ F (f j)) hF
    (fun i j ↦ (hc i j).map F.toMonoidHom)
  let s : Fin (Module.finrank K V) ≃ Fin n :=
    finCongr (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  let b := c.reindex s
  let w (i : Fin n) := v (s.symm i)
  let Q : (Matrix (Fin n) (Fin n) K)ˣ :=
    ⟨b.toMatrix b₀, b₀.toMatrix b, b.toMatrix_mul_toMatrix_flip b₀,
      b₀.toMatrix_mul_toMatrix_flip b⟩
  refine ⟨Q, w, fun j ↦ ?_⟩
  change b.toMatrix b₀ * f j * b₀.toMatrix b = _
  have he : (F (f j)).toMatrix b₀ b₀ = f j := LinearMap.toMatrix_toLin b₀ b₀ _
  rw [← he, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  ext i k
  rw [LinearMap.toMatrix_apply]
  have hEig : F (f j) (b k) = w k j • b k := by
    simpa only [b, w, Module.Basis.reindex_apply] using hcv (s.symm k) j
  rw [hEig, map_smul, Module.Basis.repr_self]
  by_cases hik : i = k
  · subst k
    simp
  · simp [Matrix.diagonal_apply_ne _ hik, Ne.symm hik]

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open scoped Matrix

namespace Langlands.RealCoveringGroups

variable {n : ℕ}
local notation "MR" => Matrix (Fin n) (Fin n) ℝ
local notation "MC" => Matrix (Fin n) (Fin n) ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- A commuting real family of matrices with real eigenbases and one
commuting semisimple real matrix have a common complex diagonalization.
The eigenvalues of the family remain real and depend linearly on its
parameters. -/
theorem exists_jointDiagonal_of_real_family_and_semisimple
    {A : Type*} [AddCommGroup A] [Module ℝ A] (D : A →ₗ[ℝ] MR)
    (S : MR) (hS : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' S))
    (hD : ∀ X : A, ∃ (B : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (w : Fin n → ℝ),
      ∀ i, D X *ᵥ B i = w i • B i)
    (hcomm : ∀ X Y : A, Commute (D X) (D Y)) (hcommS : ∀ X : A, Commute (D X) S) :
    let c : MR →ₐ[ℝ] MC := (Algebra.ofId ℝ ℂ).mapMatrix
    ∃ (P : MCˣ) (ν : Fin n → ℂ) (w : Fin n → A →ₗ[ℝ] ℝ),
      c S = (P : MC) * Matrix.diagonal ν * ((P⁻¹ : MCˣ) : MC) ∧
      ∀ X : A, c (D X) = (P : MC) * Matrix.diagonal (fun i ↦ (w i X : ℂ)) *
        ((P⁻¹ : MCˣ) : MC) := by
  let c : MR →ₐ[ℝ] MC := (Algebra.ofId ℝ ℂ).mapMatrix
  let F (x : Option A) : MC := match x with
    | none => c S
    | some X => c (D X)
  have hs (x : Option A) : Module.End.IsSemisimple (Matrix.toLin' (F x)) := by
    cases x with
    | none =>
      exact isSemisimple_toLin_complex_of_isSemisimple_real S hS
    | some X =>
      obtain ⟨B, w, hw⟩ := hD X
      apply isSemisimple_toLin_complex_of_isSemisimple_real (D X)
      apply isSemisimple_of_eigenbasis B _ w
      intro i
      rw [Matrix.toLinAlgEquiv'_apply]
      exact hw i
  have hc (x y : Option A) : Commute (F x) (F y) := by
    cases x <;> cases y
    · exact Commute.refl _
    · exact (hcommS _).symm.map c
    · exact (hcommS _).map c
    · exact (hcomm _ _).map c
  obtain ⟨Q, μ, hQ⟩ := exists_diagonal_conjugation_of_commuting_semisimple_family F hs hc
  let P := Q⁻¹
  have hconj (x : Option A) :
      F x = (P : MC) * Matrix.diagonal (fun i ↦ μ i x) * ((P⁻¹ : MCˣ) : MC) := by
    have he : ((Q⁻¹ : MCˣ) : MC) * (Q : MC) = 1 := Units.inv_mul Q
    rw [← hQ x, show P = Q⁻¹ from rfl, inv_inv]
    simp only [mul_assoc]
    rw [he, mul_one, ← mul_assoc ((Q⁻¹ : MCˣ) : MC) (Q : MC), he, one_mul]
  let w (i : Fin n) : A →ₗ[ℝ] ℝ := {
    toFun X := (((Q : MC) * c (D X) * ((Q⁻¹ : MCˣ) : MC)) i i).re
    map_add' X Y := by
      simp only [map_add, mul_add, add_mul, Matrix.add_apply, Complex.add_re]
    map_smul' r X := by
      simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Complex.smul_re]
      rfl
  }
  have hw (X : A) (i : Fin n) : w i X = (μ i (some X)).re := by
    change (((Q : MC) * c (D X) * ((Q⁻¹ : MCˣ) : MC)) i i).re = _
    rw [show (Q : MC) * c (D X) * ((Q⁻¹ : MCˣ) : MC) =
      Matrix.diagonal (fun k ↦ μ k (some X)) from hQ (some X), Matrix.diagonal_apply_eq]
  refine ⟨P, fun i ↦ μ i none, w, hconj none, fun X ↦ ?_⟩
  have hr (i : Fin n) : μ i (some X) = (w i X : ℂ) := by
    obtain ⟨B, a, hBa⟩ := hD X
    obtain ⟨U, hU⟩ := exists_conj_eq_diagonal_of_matrix_eigenbasis (D X) B a hBa
    let Uc := Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) U
    have hUc : c (D X) = (Uc : MC) * Matrix.diagonal (fun j ↦ (a j : ℂ)) *
        ((Uc⁻¹ : MCˣ) : MC) := by
      rw [hU, map_mul, map_mul]
      change c (U : MR) * (Matrix.diagonal a).map (algebraMap ℝ ℂ) * c ((U⁻¹ : MRˣ) : MR) =
        c (U : MR) * Matrix.diagonal (fun j ↦ (a j : ℂ)) * c ((U⁻¹ : MRˣ) : MR)
      rw [Matrix.diagonal_map (map_zero (algebraMap ℝ ℂ))]
      rfl
    have hdiag : Matrix.diagonal (fun i ↦ μ i (some X)) =
        (↑(Q * Uc) : MC) * Matrix.diagonal (fun j ↦ (a j : ℂ)) *
          ((↑((Q * Uc)⁻¹)) : MC) := by
      rw [← hQ (some X)]
      change (Q : MC) * c (D X) * ((Q⁻¹ : MCˣ) : MC) = _
      rw [hUc, mul_inv_rev]
      simp only [Units.val_mul, mul_assoc]
    obtain ⟨z, hz⟩ := exists_real_of_diagonal_conj_diagonal (Q * Uc) _ a hdiag i
    rw [hw, hz, Complex.ofReal_re]
  rw [show (fun i ↦ (w i X : ℂ)) = fun i ↦ μ i (some X) from funext fun i ↦ (hr i).symm]
  exact hconj (some X)

end Langlands.RealCoveringGroups

end
end


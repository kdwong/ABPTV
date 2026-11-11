import LanglandsLean.AlgebraicGroups.Tori.CocharacterComplexPoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineRankOneIntegration
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Matrix.Normed

/-!
# The value at minus one of the original algebraic cocharacter

The home node is `tori.cocharacter_neg_one_exponential`, in
`AlgebraicGroups.Tori`. This is an algebraic ingredient of the diagonal
coroot comparison preceding ABPTV (4.7), and its evaluation at minus one,
p. 711. It is not a separately numbered theorem of the paper.

For the existing real group schemes and an actual cocharacter into the
original general linear group scheme, the same Laurent regular functions
construct its real and complex matrix values. Differentiating those
functions along exp(ct) gives a common differential D, multiplied by c.
The imaginary one-parameter subgroup therefore has derivative iD.
One-parameter exponential uniqueness at pi identifies the original
real value at minus one with exp(i pi D).

## Conversion glossary

`complexRepresentationOfRealMatrices` is the existing standard complex
linear action of the original real matrix representation. The
proof-local algebra equivalence is the existing `Matrix.toLinAlgEquiv'`
followed by `Module.End.toContinuousLinearMap`. It acts on the same
finite-dimensional complex vector space. Mathlib's elementwise matrix
norm is opened only for the proof-local coordinate differentiation;
the original matrix topology and operations are retained. The real
endomorphism-algebra structure is the canonical scalar restriction.

The complex exponential unit is the original exponential with its
nonvanishing proof. All auxiliary definitions and lemmas are private;
no replacement group, cocharacter, representation space, or exponential
is introduced. The complex-valued point map and Laurent coordinate
family are constructed from the given algebraic cocharacter, rather
than supplied as hypotheses.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj

namespace Langlands.Tori

set_option backward.isDefEq.respectTransparency false

private def complexExpUnit (z : ℂ) : ℂˣ := Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)

private theorem exists_laurent_eval_exp_deriv (p : LaurentPolynomial ℝ) :
    ∃ d : ℂ, ∀ c : ℂ,
      HasDerivAt
        (fun t : ℝ ↦ LaurentPolynomial.eval₂ (algebraMap ℝ ℂ)
          (complexExpUnit (c * (t : ℂ))) p) (c * d) 0 := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨d, hd⟩ := hp
      obtain ⟨e, he⟩ := hq
      refine ⟨d + e, fun c ↦ ?_⟩
      convert! (hd c).add (he c) using 1
      · funext t
        exact map_add _ p q
      · exact mul_add c d e
  | C_mul_T n a =>
      refine ⟨(a : ℂ) * (n : ℂ), fun c ↦ ?_⟩
      have hfn : (fun t : ℝ ↦ LaurentPolynomial.eval₂ (algebraMap ℝ ℂ)
          (complexExpUnit (c * (t : ℂ))) (LaurentPolynomial.C a * LaurentPolynomial.T n)) =
          fun t : ℝ ↦ (a : ℂ) * Complex.exp (((n : ℂ) * c) * (t : ℂ)) := by
        funext t
        rw [LaurentPolynomial.eval₂_C_mul_T, Units.val_zpow_eq_zpow_val]
        change (a : ℂ) * Complex.exp (c * (t : ℂ)) ^ n = _
        rw [← Complex.exp_int_mul]
        simp only [mul_assoc]
      have hlin : HasDerivAt (fun t : ℝ ↦ ((n : ℂ) * c) * (t : ℂ)) ((n : ℂ) * c) 0 := by
        simpa only [Complex.ofReal_one, mul_one, id_eq] using
          ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul ((n : ℂ) * c))
      have hmon := hlin.cexp.const_mul (a : ℂ)
      rw [hfn]
      apply hmon.congr_deriv
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      ring

private theorem complexExpUnit_zero : complexExpUnit 0 = 1 := by
  apply Units.ext
  exact Complex.exp_zero

private theorem complexExpUnit_add (z w : ℂ) :
    complexExpUnit (z + w) = complexExpUnit z * complexExpUnit w := by
  apply Units.ext
  exact Complex.exp_add z w

private theorem laurent_eval_complex_of_real (x : ℝˣ) (p : LaurentPolynomial ℝ) :
    LaurentPolynomial.eval₂ (algebraMap ℝ ℂ)
      (Units.map (algebraMap ℝ ℂ).toMonoidHom x) p =
      algebraMap ℝ ℂ (LaurentPolynomial.eval₂ (RingHom.id ℝ) x p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
      rw [LaurentPolynomial.eval₂_C_mul_T, LaurentPolynomial.eval₂_C_mul_T]
      rw [← (Units.map (algebraMap ℝ ℂ).toMonoidHom).map_zpow]
      simp only [Units.coe_map, RingHom.id_apply, map_mul]
      rfl

private theorem complex_cocharacter_matrix_real (n : ℕ)
    (f : CocharacterGroup (CommRingCat.of ℝ) (TauCeti.GeneralLinear.groupScheme ℝ n))
    (L : ℂˣ →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (p : Matrix (Fin n) (Fin n) (LaurentPolynomial ℝ))
    (hL : ∀ z i j, L z i j = LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) z (p i j))
    (hR : ∀ x i j,
      TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ (cocharacterRealMap f x) i j =
        LaurentPolynomial.eval₂ (RingHom.id ℝ) x (p i j))
    (x : ℝˣ) :
    (L (Units.map (algebraMap ℝ ℂ).toMonoidHom x) : Matrix (Fin n) (Fin n) ℂ) =
      (Algebra.ofId ℝ ℂ).mapMatrix
        (TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ (cocharacterRealMap f x)) := by
  ext i j
  change L _ i j = algebraMap ℝ ℂ
    (TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ (cocharacterRealMap f x) i j)
  rw [hL, hR, laurent_eval_complex_of_real]

private theorem complexExpUnit_of_real (t : ℝ) :
    complexExpUnit (t : ℂ) =
      Units.map (algebraMap ℝ ℂ).toMonoidHom
        (Units.mk0 (Real.exp t) (Real.exp_ne_zero t)) := by
  apply Units.ext
  exact (Complex.ofReal_exp t).symm

private theorem complexExpUnit_pi_I :
    complexExpUnit (Complex.I * (Real.pi : ℂ)) =
      Units.map (algebraMap ℝ ℂ).toMonoidHom (-1 : ℝˣ) := by
  apply Units.ext
  change Complex.exp (Complex.I * (Real.pi : ℂ)) = ((-1 : ℝ) : ℂ)
  simpa only [mul_comm, Complex.ofReal_neg, Complex.ofReal_one] using Complex.exp_pi_mul_I

open scoped Matrix.Norms.Elementwise in
private theorem exists_complex_matrix_exp_deriv (n : ℕ)
    (L : ℂˣ →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (p : Matrix (Fin n) (Fin n) (LaurentPolynomial ℝ))
    (hL : ∀ z i j, L z i j = LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) z (p i j))
    (e : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) :
    ∃ D : ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)), ∀ c : ℂ,
      HasDerivAt (fun t : ℝ ↦ e (L (complexExpUnit (c * (t : ℂ))))) (c • D) 0 := by
  classical
  choose d hd using fun i j : Fin n ↦ exists_laurent_eval_exp_deriv (p i j)
  let m : Matrix (Fin n) (Fin n) ℂ := fun i j ↦ d i j
  let E : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
    e.toLinearMap.toContinuousLinearMap.restrictScalars ℝ
  refine ⟨e m, fun c ↦ ?_⟩
  have hm : HasDerivAt
      (fun t : ℝ ↦ (L (complexExpUnit (c * (t : ℂ))) : Matrix (Fin n) (Fin n) ℂ))
      (c • m) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    convert! hd i j c using 1
    funext t
    exact hL _ i j
  have hh := E.hasFDerivAt.comp_hasDerivAt
    (f := fun t : ℝ ↦ (L (complexExpUnit (c * (t : ℂ))) : Matrix (Fin n) (Fin n) ℂ))
    (f' := c • m) (0 : ℝ) (by convert! hm)
  change HasDerivAt (fun t : ℝ ↦ e (L (complexExpUnit (c * (t : ℂ)))))
    (e (c • m)) 0 at hh
  simpa only [map_smul] using hh

/-- The positive exponential curve of the original algebraic cocharacter is differentiable, and
its value at minus one is the imaginary exponential of its actual derivative at zero.

Blueprint: tori.cocharacter_neg_one_exponential
-/
theorem generalLinear_cocharacter_neg_one_eq_exp_deriv (n : ℕ)
    (f : CocharacterGroup (CommRingCat.of ℝ) (TauCeti.GeneralLinear.groupScheme ℝ n)) :
    let R := complexRepresentationOfRealMatrices (n := n)
      ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℝ) n ℝ).toMonoidHom.comp
        (cocharacterRealMap f))
    let C : ℝ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) := fun t ↦
      (R (Units.mk0 (Real.exp t) (Real.exp_ne_zero t)) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
    Differentiable ℝ C ∧
      (R (-1) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) =
        NormedSpace.exp (((Real.pi : ℂ) * Complex.I) • deriv C 0) := by
  classical
  let R := complexRepresentationOfRealMatrices (n := n)
    ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℝ) n ℝ).toMonoidHom.comp
      (cocharacterRealMap f))
  let C : ℝ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) := fun t ↦
    (R (Units.mk0 (Real.exp t) (Real.exp_ne_zero t)) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
  change Differentiable ℝ C ∧ (R (-1) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) = _
  let : NormedAlgebra ℝ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
    NormedAlgebra.restrictScalars ℝ ℂ _
  obtain ⟨L, p, hL, hR⟩ := exists_complex_generalLinear_cocharacter_points n f
  let e : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ]
      Module.End ℂ (Fin n → ℂ)).trans (Module.End.toContinuousLinearMap (Fin n → ℂ))
  let F (c : ℂ) (t : ℝ) := e (L (complexExpUnit (c * (t : ℂ))))
  have hFR (x : ℝˣ) :
      e (L (Units.map (algebraMap ℝ ℂ).toMonoidHom x)) =
        (R x : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) := by
    rw [complex_cocharacter_matrix_real n f L p hL hR x]
    rfl
  have hFC : F 1 = C := by
    funext t
    change e (L (complexExpUnit (1 * (t : ℂ)))) = _
    rw [one_mul, complexExpUnit_of_real, hFR]
  have h0 (c : ℂ) : F c 0 = 1 := by
    simp only [F, Complex.ofReal_zero, mul_zero, complexExpUnit_zero, map_one, Units.val_one]
  have hmul (c : ℂ) (s t : ℝ) : F c (s + t) = F c s * F c t := by
    simp only [F, Complex.ofReal_add, mul_add, complexExpUnit_add, map_mul, Units.val_mul]
  obtain ⟨D, hD⟩ := exists_complex_matrix_exp_deriv n L p hL e
  have hdC : HasDerivAt C D 0 := by
    have h := hD 1
    change HasDerivAt (F 1) (1 • D) 0 at h
    simpa only [hFC, one_smul] using h
  have hmulC (s t : ℝ) : C (s + t) = C s * C t := by
    simpa only [hFC] using hmul 1 s t
  refine ⟨fun t ↦ (hasDerivAt_oneParameter_algebra C D hmulC hdC t).differentiableAt, ?_⟩
  have hpi : F Complex.I Real.pi = (R (-1) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) := by
    change e (L (complexExpUnit (Complex.I * (Real.pi : ℂ)))) = _
    rw [complexExpUnit_pi_I, hFR]
  have he := oneParameter_algebra_eq_exp (F Complex.I) (Complex.I • D)
    (h0 Complex.I) (hmul Complex.I) (hD Complex.I) Real.pi
  have hs : (Real.pi : ℝ) • (Complex.I • D) = ((Real.pi : ℂ) * Complex.I) • D := by
    rw [← IsScalarTower.algebraMap_smul ℂ Real.pi (Complex.I • D), smul_smul]
    rfl
  rw [← hpi, he, hs, hdC.deriv]

end Langlands.Tori

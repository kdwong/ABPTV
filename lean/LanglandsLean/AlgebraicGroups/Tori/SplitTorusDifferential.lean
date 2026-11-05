import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Differentials of characters in split torus coordinates

In a basis of the character lattice, the character with integer exponents
`m` is the monomial with those exponents on the open set of nonzero
coordinates. Its differential at the identity recovers all the exponents.
-/

open scoped BigOperators

namespace Langlands.Tori

/-- The differential of an integer monomial at the all-ones point. -/
theorem hasFDerivAt_splitTorus_monomial {n : ℕ} (m : Fin n → ℤ) :
    HasFDerivAt (fun t : Fin n → ℝ ↦ ∏ i, t i ^ m i)
      (∑ i, (m i : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
      (1 : Fin n → ℝ) := by
  let p (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h (i : Fin n) : HasFDerivAt (fun t : Fin n → ℝ ↦ t i ^ m i)
      ((m i : ℝ) • p i) (1 : Fin n → ℝ) := by
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ m i) (m i : ℝ) 1 := by
      simpa only [one_zpow, mul_one] using hasDerivAt_zpow (m i) (1 : ℝ) (Or.inl one_ne_zero)
    exact hd.comp_hasFDerivAt (1 : Fin n → ℝ) (p i).hasFDerivAt
  simpa only [Finset.prod_const_one, Pi.one_apply, one_zpow, one_smul] using
    (HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ ↦ h i))

/-- Two integer monomials with the same differential at the identity have
the same exponent in each coordinate. -/
theorem injective_fderiv_splitTorus_monomial (n : ℕ) :
    Function.Injective (fun m : Fin n → ℤ ↦
      fderiv ℝ (fun t : Fin n → ℝ ↦ ∏ i, t i ^ m i) (1 : Fin n → ℝ)) := by
  intro m m' h
  change fderiv ℝ (fun t : Fin n → ℝ ↦ ∏ i, t i ^ m i) (1 : Fin n → ℝ) =
    fderiv ℝ (fun t : Fin n → ℝ ↦ ∏ i, t i ^ m' i) (1 : Fin n → ℝ) at h
  rw [(hasFDerivAt_splitTorus_monomial m).fderiv,
    (hasFDerivAt_splitTorus_monomial m').fderiv] at h
  funext i
  have hi := congrArg (fun D : (Fin n → ℝ) →L[ℝ] ℝ ↦ D (Pi.single i 1)) h
  apply Int.cast_injective (α := ℝ)
  simpa [sum_apply, Pi.single_apply, smul_eq_mul, Finset.sum_ite_eq'] using hi

end Langlands.Tori

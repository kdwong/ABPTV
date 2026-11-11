import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

private def binomialPolynomial (B : Type*) [CommRing B] [Algebra ℝ B] (j : ℕ) : Polynomial B :=
  algebraMap ℝ (Polynomial B) ((j.factorial : ℝ)⁻¹) * descPochhammer B j

private theorem eval_binomialPolynomial_natCast {B : Type*} [CommRing B] [Algebra ℝ B]
    (q j : ℕ) : (binomialPolynomial B j).eval (q : B) = (q.choose j : B) := by
  change (Polynomial.evalRingHom (q : B)) (binomialPolynomial B j) = _
  rw [binomialPolynomial, map_mul]
  change ((Polynomial.aeval (q : B)).restrictScalars ℝ)
    (algebraMap ℝ (Polynomial B) ((j.factorial : ℝ)⁻¹)) *
      (descPochhammer B j).eval (q : B) = _
  rw [AlgHom.commutes, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
    ← map_natCast (algebraMap ℝ B), ← map_mul, inv_mul_cancel₀ (by positivity), map_one, one_mul]

private theorem aeval_descPochhammer_eps {B : Type*} [CommRing B] (j : ℕ) :
    Polynomial.aeval (DualNumber.eps : DualNumber B) (descPochhammer B (j + 1)) =
      TrivSqZeroExt.inr ((-1 : B) ^ j * (j.factorial : B)) := by
  induction j with
  | zero =>
      rw [show (0 : ℕ) + 1 = 1 from rfl, descPochhammer_one, Polynomial.aeval_X,
        pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
      rfl
  | succ j ih =>
      rw [descPochhammer_succ_right, map_mul, ih, map_sub, Polynomial.aeval_X, map_natCast]
      apply TrivSqZeroExt.ext <;> simp [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      ring

private theorem aeval_binomialPolynomial_eps {B : Type*} [CommRing B] [Algebra ℝ B] (j : ℕ) :
    Polynomial.aeval (DualNumber.eps : DualNumber B) (binomialPolynomial B (j + 1)) =
      TrivSqZeroExt.inr (algebraMap ℝ B ((-1 : ℝ) ^ j / (j + 1 : ℝ))) := by
  let e := (Polynomial.aeval (DualNumber.eps : DualNumber B) : Polynomial B →ₐ[B] DualNumber B).restrictScalars ℝ
  change e (binomialPolynomial B (j + 1)) = _
  rw [binomialPolynomial, map_mul, AlgHom.commutes]
  change algebraMap ℝ (DualNumber B) (((j + 1).factorial : ℝ)⁻¹) *
    Polynomial.aeval (DualNumber.eps : DualNumber B) (descPochhammer B (j + 1)) = _
  rw [aeval_descPochhammer_eps, TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.inl_mul_inr]
  have h (j : ℕ) : ((j + 1).factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ j * (j.factorial : ℝ)) =
      (-1 : ℝ) ^ j / (j + 1 : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
  rw [← h j]
  simp

/-- The truncated logarithm of the identity plus a nilpotent matrix.
The bound `d` may be any integer for which `N ^ d = 0`.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
def unipotentMatrixLog {B : Type*} [CommRing B] [Algebra ℝ B] {n : ℕ}
    (d : ℕ) (N : Matrix (Fin n) (Fin n) B) : Matrix (Fin n) (Fin n) B :=
  ∑ j ∈ Finset.range d, (algebraMap ℝ B ((-1 : ℝ) ^ j / (j + 1 : ℝ))) • N ^ (j + 1)

private theorem sum_binomial_nilpotent {B R : Type*} [CommRing B] [Ring R] [Algebra B R]
    (N : R) {d : ℕ} (hN : N ^ d = 0) (q : ℕ) :
    (∑ j ∈ Finset.range d, (q.choose j : B) • N ^ j) = (1 + N) ^ q := by
  have hp := (Commute.one_right N).add_pow q
  rw [add_comm N 1] at hp
  simp only [one_pow, mul_one] at hp
  have hs (j : ℕ) : (q.choose j : B) • N ^ j = N ^ j * (q.choose j : R) := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_comm]
  simp_rw [hs]
  rw [hp]
  calc
    _ = ∑ j ∈ Finset.range (max d (q + 1)), N ^ j * (q.choose j : R) := by
      apply Finset.sum_subset (Finset.range_mono (le_max_left d (q + 1)))
      intro j _ hn
      have hd : d ≤ j := Nat.le_of_not_gt (fun h ↦ hn (Finset.mem_range.mpr h))
      rw [pow_eq_zero_of_le hd hN, zero_mul]
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.range_mono (le_max_right d (q + 1)))
      intro j _ hn
      have hq : q < j := by simpa [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn
      rw [Nat.choose_eq_zero_of_lt hq, Nat.cast_zero, mul_zero]

/-- The powers of an invertible matrix with nilpotent deviation from the
identity interpolate to an invertible matrix over the polynomial ring.
Evaluation at the square-zero parameter gives the identity plus the
infinitesimal matrix logarithm.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_unipotentPolynomialPowers_with_logarithm {B : Type*} [CommRing B] [Algebra ℝ B] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) B)
    (d : ℕ) (hd : ((g : Matrix (Fin n) (Fin n) B) - 1) ^ d = 0) :
    ∃ v : Matrix.GeneralLinearGroup (Fin n) (Polynomial B),
      (∀ q : ℕ, Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom (q : B)) v = g ^ q) ∧
      ∀ i k, Polynomial.aeval (DualNumber.eps : DualNumber B) (v.val i k) =
        ⟨(1 : Matrix (Fin n) (Fin n) B) i k,
          unipotentMatrixLog d ((g : Matrix (Fin n) (Fin n) B) - 1) i k⟩ := by
  let N := (g : Matrix (Fin n) (Fin n) B) - 1
  have hd' : N ^ (d + 1) = 0 := pow_eq_zero_of_le (Nat.le_succ d) hd
  let N' := (Polynomial.C : B →+* Polynomial B).mapMatrix N
  have hN' : IsNilpotent N' := (show IsNilpotent N from ⟨d, hd⟩).map
    (Polynomial.C : B →+* Polynomial B).mapMatrix
  let Y := ∑ j ∈ Finset.range d, binomialPolynomial B (j + 1) • N' ^ (j + 1)
  have hY : IsNilpotent Y := by
    apply Commute.isNilpotent_sum
    · intro j _
      exact (hN'.pow_of_pos (Nat.succ_ne_zero j)).smul _
    · intro i j _ _
      exact (((Commute.refl N').pow_pow (i + 1) (j + 1)).smul_left _).smul_right _
  obtain ⟨v, hv⟩ := hY.isUnit_one_add
  refine ⟨v, fun q ↦ Units.ext ?_, ?_⟩
  · change (Polynomial.evalRingHom (q : B)).mapMatrix (v : Matrix (Fin n) (Fin n) (Polynomial B)) =
      (g : Matrix (Fin n) (Fin n) B) ^ q
    rw [hv, map_add, map_one]
    have hmapN : (Polynomial.evalRingHom (q : B)).mapMatrix N' = N := by
      ext i j
      exact Polynomial.eval_C
    have hs (j : ℕ) : (Polynomial.evalRingHom (q : B)).mapMatrix
        (binomialPolynomial B j • N' ^ j) = (q.choose j : B) • N ^ j := by
      rw [RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul _),
        ← RingHom.mapMatrix_apply, map_pow, hmapN]
      change (binomialPolynomial B j).eval (q : B) • N ^ j = _
      rw [eval_binomialPolynomial_natCast]
    have hq := sum_binomial_nilpotent (B := B) N hd' q
    rw [Finset.sum_range_succ'] at hq
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_smul] at hq
    rw [show 1 + N = (g : Matrix (Fin n) (Fin n) B) by simp [N]] at hq
    simp only [Y, map_sum, hs]
    simpa only [add_comm] using hq
  · intro i k
    let e := (Polynomial.aeval (DualNumber.eps : DualNumber B) : Polynomial B →ₐ[B] DualNumber B).toRingHom
    let c := TrivSqZeroExt.inlHom B B
    have hmapN : e.mapMatrix N' = c.mapMatrix N := by
      apply Matrix.ext
      intro i k
      exact Polynomial.aeval_C (R := B) (DualNumber.eps : DualNumber B) _
    have hp (l : ℕ) : e ((N' ^ l) i k) = c ((N ^ l) i k) := by
      have h : e.mapMatrix (N' ^ l) = c.mapMatrix (N ^ l) := by rw [map_pow, map_pow, hmapN]
      exact congrArg (fun M : Matrix (Fin n) (Fin n) (DualNumber B) ↦ M i k) h
    change e (v.val i k) = _
    rw [hv, Matrix.add_apply, map_add]
    have hOne : e ((1 : Matrix (Fin n) (Fin n) (Polynomial B)) i k) =
        c ((1 : Matrix (Fin n) (Fin n) B) i k) := by
      by_cases h : i = k <;> simp [Matrix.one_apply, h]
    have hs (j : ℕ) : e ((binomialPolynomial B (j + 1) • N' ^ (j + 1)) i k) =
        TrivSqZeroExt.inr (algebraMap ℝ B ((-1 : ℝ) ^ j / (j + 1 : ℝ)) * (N ^ (j + 1)) i k) := by
      change e (binomialPolynomial B (j + 1) * (N' ^ (j + 1)) i k) = _
      rw [map_mul, hp]
      change Polynomial.aeval (DualNumber.eps : DualNumber B) (binomialPolynomial B (j + 1)) *
        TrivSqZeroExt.inl ((N ^ (j + 1)) i k) = _
      rw [aeval_binomialPolynomial_eps, TrivSqZeroExt.inr_mul_inl]
      rfl
    simp only [hOne, Y, Matrix.sum_apply, map_sum, hs, ← TrivSqZeroExt.inr_sum]
    apply TrivSqZeroExt.ext
    · simp [c]
    · simp only [c, TrivSqZeroExt.snd_add, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, unipotentMatrixLog, N, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul]
      rfl

/-- Interpolation of the nonnegative powers of a unipotent matrix.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_unipotentPolynomialPowers {B : Type*} [CommRing B] [Algebra ℝ B] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) B)
    (hg : IsNilpotent ((g : Matrix (Fin n) (Fin n) B) - 1)) :
    ∃ v : Matrix.GeneralLinearGroup (Fin n) (Polynomial B),
      ∀ q : ℕ, Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom (q : B)) v = g ^ q := by
  obtain ⟨d, hd⟩ := hg
  obtain ⟨v, hv, _⟩ := exists_unipotentPolynomialPowers_with_logarithm g d hd
  exact ⟨v, hv⟩

private theorem aeval_inl_add_eps {B D : Type*} [CommRing B] [CommRing D] [Algebra B D]
    (s : D) (p : Polynomial B) :
    p.aeval (TrivSqZeroExt.inl s + (DualNumber.eps : DualNumber D)) =
      ⟨p.aeval s, p.derivative.aeval s⟩ := by
  have h (q : Polynomial B) : q.aeval (TrivSqZeroExt.inl s : DualNumber D) =
      TrivSqZeroExt.inl (q.aeval s) := by
    simpa using Polynomial.aeval_algHom_apply (TrivSqZeroExt.inlAlgHom B D D) s q
  rw [Polynomial.aeval_add_of_sq_eq_zero _ _ _ DualNumber.eps_pow_two, h, h]
  apply TrivSqZeroExt.ext <;> simp

/-- Evaluation at the dual-number parameter retains exactly the constant
and linear coefficients of a polynomial.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem polynomial_aeval_eps_eq_coeff {B : Type*} [CommRing B] (p : Polynomial B) :
    p.aeval (DualNumber.eps : DualNumber B) = ⟨p.coeff 0, p.coeff 1⟩ := by
  simpa [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative] using
    aeval_inl_add_eps (0 : B) p

/-- A polynomial over a real algebra is determined by its evaluations at
finite sums of square-zero elements in all coefficient algebras.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem polynomial_eq_zero_of_aeval_squareZeroSums {B : Type u} [CommRing B] [Algebra ℝ B]
    (p : Polynomial B)
    (h : ∀ (D : Type u) [CommRing D] [Algebra B D] (s : D),
      s ∈ AddSubmonoid.closure {t : D | t ^ 2 = 0} → p.aeval s = 0) : p = 0 := by
  let vanishes (q : Polynomial B) : Prop :=
    ∀ (D : Type u) [CommRing D] [Algebra B D] (s : D),
      s ∈ AddSubmonoid.closure {t : D | t ^ 2 = 0} → q.aeval s = 0
  have hstep (q : Polynomial B) (hq : vanishes q) : vanishes q.derivative := by
    intro D _ _ s hs
    let H := AddSubmonoid.closure {t : DualNumber D | t ^ 2 = 0}
    have hi : (TrivSqZeroExt.inl s : DualNumber D) ∈ H := by
      refine AddSubmonoid.closure_induction ?_ ?_ ?_ hs
      · intro t ht
        apply AddSubmonoid.subset_closure
        change (TrivSqZeroExt.inlAlgHom B D D t) ^ 2 = 0
        rw [← map_pow, show t ^ 2 = 0 from ht, map_zero]
      · rw [TrivSqZeroExt.inl_zero]
        exact H.zero_mem
      · intro a b _ _ ha hb
        simpa only [TrivSqZeroExt.inl_add] using H.add_mem ha hb
    have he : (DualNumber.eps : DualNumber D) ∈ H :=
      AddSubmonoid.subset_closure DualNumber.eps_pow_two
    have hz := hq (DualNumber D) (TrivSqZeroExt.inl s + DualNumber.eps) (H.add_mem hi he)
    rw [aeval_inl_add_eps] at hz
    exact congrArg TrivSqZeroExt.snd hz
  have hzero (q : Polynomial B) (hq : vanishes q) : q.coeff 0 = 0 := by
    simpa only [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Algebra.algebraMap_self_apply]
      using hq B 0 (AddSubmonoid.zero_mem _)
  change vanishes p at h
  suffices ∀ d (p : Polynomial B), p.natDegree = d → vanishes p → p = 0 by
    exact this p.natDegree p rfl h
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p hp h
    by_cases hd : p.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hzero p h, map_zero]
    have hder : p.derivative = 0 :=
      ih p.derivative.natDegree (hp ▸ Polynomial.natDegree_derivative_lt hd) p.derivative
        rfl (hstep p h)
    apply Polynomial.ext
    intro k
    cases k with
    | zero => simpa using hzero p h
    | succ k =>
      have hk : (p.coeff (k + 1)) * (k + 1 : B) = 0 := by
        have he := congrArg (fun q : Polynomial B ↦ q.coeff k) hder
        simpa only [Polynomial.coeff_derivative, Polynomial.coeff_zero] using he
      have hu : IsUnit (k + 1 : B) := by
        simpa only [map_add, map_natCast, map_one] using
          (isUnit_iff_ne_zero.mpr (show (k + 1 : ℝ) ≠ 0 by positivity)).map (algebraMap ℝ B)
      simpa only [Polynomial.coeff_zero] using hu.mul_right_cancel (hk.trans (zero_mul _).symm)

/-- The square-zero increment in the addition law gives the formal
differential equation for the matrix of a polynomial power curve.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem matrixPolynomial_derivative_of_eps_add {B : Type*} [CommRing B]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial B)) (L : Matrix (Fin n) (Fin n) B)
    (hlog : ∀ i k, ((M i k).aeval (DualNumber.eps : DualNumber B)).snd = L i k)
    (hadd :
      M.map (Polynomial.aeval (TrivSqZeroExt.inl Polynomial.X +
        (DualNumber.eps : DualNumber (Polynomial B))) : Polynomial B →ₐ[B] DualNumber (Polynomial B)) =
        M.map (Polynomial.aeval (TrivSqZeroExt.inl (Polynomial.X : Polynomial B)) :
          Polynomial B →ₐ[B] DualNumber (Polynomial B)) *
        M.map (Polynomial.aeval (DualNumber.eps : DualNumber (Polynomial B)) :
          Polynomial B →ₐ[B] DualNumber (Polynomial B))) :
    M.map Polynomial.derivative = M * L.map Polynomial.C := by
  have hX (q : Polynomial B) : q.aeval (TrivSqZeroExt.inl (Polynomial.X : Polynomial B) :
      DualNumber (Polynomial B)) = TrivSqZeroExt.inl q := by
    simpa only [TrivSqZeroExt.inlAlgHom_apply, Polynomial.aeval_X_left_apply] using
      Polynomial.aeval_algHom_apply (TrivSqZeroExt.inlAlgHom B (Polynomial B) (Polynomial B))
        Polynomial.X q
  have heps (i k : Fin n) : ((M i k).aeval (DualNumber.eps : DualNumber (Polynomial B))).snd =
      Polynomial.C (L i k) := by
    have hb : (M i k).derivative.aeval (0 : B) = L i k := by
      have h := congrArg TrivSqZeroExt.snd (aeval_inl_add_eps (0 : B) (M i k))
      simpa [hlog i k] using h.symm
    have h := congrArg TrivSqZeroExt.snd (aeval_inl_add_eps (0 : Polynomial B) (M i k))
    have hC : (M i k).derivative.aeval (0 : Polynomial B) =
        Polynomial.C ((M i k).derivative.aeval (0 : B)) := by
      simpa using Polynomial.aeval_algHom_apply (Algebra.ofId B (Polynomial B)) (0 : B)
        (M i k).derivative
    simpa [hb, hC] using h
  apply Matrix.ext
  intro i k
  let s := TrivSqZeroExt.sndHom (Polynomial B) (Polynomial B)
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) (DualNumber (Polynomial B)) ↦ s (A i k)) hadd
  change ((M i k).aeval (TrivSqZeroExt.inl (Polynomial.X : Polynomial B) +
    (DualNumber.eps : DualNumber (Polynomial B)))).snd =
    s (∑ j, (M i j).aeval (TrivSqZeroExt.inl (Polynomial.X : Polynomial B) :
      DualNumber (Polynomial B)) * (M j k).aeval (DualNumber.eps : DualNumber (Polynomial B))) at h
  rw [aeval_inl_add_eps, map_sum] at h
  change Polynomial.derivative (M i k) = ∑ j, M i j * Polynomial.C (L j k)
  simpa only [s, TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_mk,
    Polynomial.aeval_X_left_apply, hX, DualNumber.snd_mul,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, heps, zero_mul, add_zero] using h

private theorem matrixPolynomial_factorial_smul_coeff {B : Type*} [CommRing B]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial B)) (L : Matrix (Fin n) (Fin n) B)
    (hder : M.map Polynomial.derivative = M * L.map Polynomial.C) (j : ℕ) :
    (j.factorial : B) • M.map (fun p ↦ p.coeff j) =
      M.map (fun p ↦ p.coeff 0) * L ^ j := by
  let C (j : ℕ) := M.map (fun p ↦ p.coeff j)
  have hrec (j : ℕ) : (j + 1 : B) • C (j + 1) = C j * L := by
    apply Matrix.ext
    intro i k
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) (Polynomial B) ↦ (A i k).coeff j) hder
    change ((Polynomial.derivative (M i k)).coeff j) =
      (∑ l, M i l * Polynomial.C (L l k)).coeff j at h
    rw [Polynomial.coeff_derivative, Polynomial.finsetSum_coeff] at h
    simp only [Polynomial.coeff_mul_C] at h
    change (j + 1 : B) * (M i k).coeff (j + 1) = ∑ l, (M i l).coeff j * L l k
    rwa [mul_comm]
  change (j.factorial : B) • C j = C 0 * L ^ j
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm (j + 1 : B), mul_smul,
        hrec, ← Matrix.smul_mul, ih, pow_succ, Matrix.mul_assoc]

/-- Two polynomial solutions of `M' = M L` with the same value at zero coincide.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem matrixPolynomial_eq_of_derivative {B : Type*} [CommRing B] [Algebra ℝ B]
    {n : ℕ} (M N : Matrix (Fin n) (Fin n) (Polynomial B)) (L : Matrix (Fin n) (Fin n) B)
    (hzero : M.map (fun p ↦ p.coeff 0) = N.map (fun p ↦ p.coeff 0))
    (hM : M.map Polynomial.derivative = M * L.map Polynomial.C)
    (hN : N.map Polynomial.derivative = N * L.map Polynomial.C) : M = N := by
  apply Matrix.ext
  intro i k
  apply Polynomial.ext
  intro j
  have hj := (matrixPolynomial_factorial_smul_coeff M L hM j).trans
    ((congrArg (fun A ↦ A * L ^ j) hzero).trans
      (matrixPolynomial_factorial_smul_coeff N L hN j).symm)
  have hcancel (A : Matrix (Fin n) (Fin n) B) :
      algebraMap ℝ B ((j.factorial : ℝ)⁻¹) • ((j.factorial : B) • A) = A := by
    rw [smul_smul, ← map_natCast (algebraMap ℝ B), ← map_mul,
      inv_mul_cancel₀ (by positivity), map_one, one_smul]
  have he := congrArg (fun A : Matrix (Fin n) (Fin n) B ↦
    algebraMap ℝ B ((j.factorial : ℝ)⁻¹) • A) hj
  simp only [hcancel] at he
  exact congrArg (fun A : Matrix (Fin n) (Fin n) B ↦ A i k) he

/-- The polynomial matrix equation `M' = M L` with `M(0) = 1`
forces the coefficients of the finite exponential of `L`.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_matrixPolynomial_exp_of_derivative {B : Type*} [CommRing B] [Algebra ℝ B]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial B)) (L : Matrix (Fin n) (Fin n) B)
    (hzero : M.map (fun p ↦ p.coeff 0) = 1)
    (hder : M.map Polynomial.derivative = M * L.map Polynomial.C) :
    ∃ d : ℕ, L ^ d = 0 ∧ ∀ i k, M i k = ∑ j ∈ Finset.range d,
      Polynomial.monomial j ((algebraMap ℝ B ((j.factorial : ℝ)⁻¹) • L ^ j) i k) := by
  let C (j : ℕ) := M.map (fun p ↦ p.coeff j)
  have hfac (j : ℕ) : (j.factorial : B) • C j = L ^ j := by
    simpa only [hzero, one_mul] using matrixPolynomial_factorial_smul_coeff M L hder j
  have hcoeff (j : ℕ) : C j = algebraMap ℝ B ((j.factorial : ℝ)⁻¹) • L ^ j := by
    rw [← hfac, smul_smul, ← map_natCast (algebraMap ℝ B), ← map_mul,
      inv_mul_cancel₀ (by positivity), map_one, one_smul]
  let d := (Finset.univ.sup fun a : Fin n × Fin n ↦ (M a.1 a.2).natDegree) + 1
  have hdegree (i k : Fin n) : (M i k).natDegree < d := by
    apply Nat.lt_succ_of_le
    exact Finset.le_sup (f := fun a : Fin n × Fin n ↦ (M a.1 a.2).natDegree) (Finset.mem_univ (i, k))
  have hd : C d = 0 := by
    ext i k
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdegree i k)
  refine ⟨d, ?_, fun i k ↦ ?_⟩
  · rw [← hfac d, hd, smul_zero]
  · refine ((M i k).as_sum_range' d (hdegree i k)).trans (Finset.sum_congr rfl ?_)
    intro j _
    rw [show (M i k).coeff j = (algebraMap ℝ B ((j.factorial : ℝ)⁻¹) • L ^ j) i k from
      congrArg (fun A : Matrix (Fin n) (Fin n) B ↦ A i k) (hcoeff j)]

/-- The finite exponential of a nilpotent matrix is a polynomial matrix unit.
Its coefficient of degree `j` is `L^j/j!`.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_matrixPolynomial_exp {B : Type*} [CommRing B] [Algebra ℝ B]
    {n : ℕ} (L : Matrix (Fin n) (Fin n) B) (d : ℕ) (hd : L ^ (d + 1) = 0) :
    ∃ v : Matrix.GeneralLinearGroup (Fin n) (Polynomial B), ∀ j : ℕ,
      v.val.map (fun p ↦ p.coeff j) = algebraMap ℝ B ((j.factorial : ℝ)⁻¹) • L ^ j := by
  let c (j : ℕ) := algebraMap ℝ B ((j.factorial : ℝ)⁻¹)
  let K := (Polynomial.C : B →+* Polynomial B).mapMatrix L
  let Y := ∑ j ∈ Finset.range d, Polynomial.monomial (j + 1) (c (j + 1)) • K ^ (j + 1)
  have hK : IsNilpotent K := (show IsNilpotent L from ⟨d + 1, hd⟩).map
    (Polynomial.C : B →+* Polynomial B).mapMatrix
  have hY : IsNilpotent Y := by
    apply Commute.isNilpotent_sum
    · intro j _
      exact (hK.pow_of_pos (Nat.succ_ne_zero j)).smul _
    · intro i j _ _
      exact (((Commute.refl K).pow_pow (i + 1) (j + 1)).smul_left _).smul_right _
  obtain ⟨v, hv⟩ := hY.isUnit_one_add
  refine ⟨v, fun j ↦ Matrix.ext fun i k ↦ ?_⟩
  have hKpow (q : ℕ) : (K ^ q) i k = Polynomial.C ((L ^ q) i k) := by
    have h := (map_pow (Polynomial.C : B →+* Polynomial B).mapMatrix L q).symm
    exact congrArg (fun M : Matrix (Fin n) (Fin n) (Polynomial B) ↦ M i k) h
  have hone : (1 : Matrix (Fin n) (Fin n) (Polynomial B)) i k =
      Polynomial.C ((1 : Matrix (Fin n) (Fin n) B) i k) := by
    by_cases h : i = k <;> simp [Matrix.one_apply, h]
  change (v.val i k).coeff j = c j * (L ^ j) i k
  rw [hv, Matrix.add_apply, hone, Polynomial.coeff_add, Polynomial.coeff_C]
  simp only [Y, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.finsetSum_coeff, hKpow, Polynomial.coeff_mul_C, Polynomial.coeff_monomial]
  cases j with
  | zero => simp [c]
  | succ j =>
    simp only [Nat.succ_ne_zero, if_false, zero_add, Nat.add_right_cancel_iff,
      ite_mul, zero_mul, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · have hpow : L ^ (j + 1) = 0 := pow_eq_zero_of_le
        (Nat.succ_le_succ (Nat.le_of_not_gt (fun hj ↦ h (Finset.mem_range.mpr hj)))) hd
      simp [hpow]

/-- The coefficients of the finite exponential of `L` give the polynomial
differential equation `M' = M L`.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem matrixPolynomial_exp_derivative {B : Type*} [CommRing B] [Algebra ℝ B]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial B)) (L : Matrix (Fin n) (Fin n) B)
    (hcoeff : ∀ j : ℕ, M.map (fun p ↦ p.coeff j) =
      algebraMap ℝ B ((j.factorial : ℝ)⁻¹) • L ^ j) :
    M.map Polynomial.derivative = M * L.map Polynomial.C := by
  let C (j : ℕ) := M.map (fun p ↦ p.coeff j)
  let c (j : ℕ) := algebraMap ℝ B ((j.factorial : ℝ)⁻¹)
  have hc (j : ℕ) : (j + 1 : B) * c (j + 1) = c j := by
    dsimp only [c]
    rw [← map_natCast (algebraMap ℝ B), ← map_one (algebraMap ℝ B), ← map_add, ← map_mul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
  have hrec (j : ℕ) : (j + 1 : B) • C (j + 1) = C j * L := by
    rw [show C (j + 1) = c (j + 1) • L ^ (j + 1) from hcoeff _, smul_smul, hc,
      show C j = c j • L ^ j from hcoeff _, Matrix.smul_mul, pow_succ]
  apply Matrix.ext
  intro i k
  apply Polynomial.ext
  intro j
  change (Polynomial.derivative (M i k)).coeff j =
    (∑ l, M i l * Polynomial.C (L l k)).coeff j
  rw [Polynomial.coeff_derivative, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_mul_C]
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) B ↦ A i k) (hrec j)
  change (j + 1 : B) * (M i k).coeff (j + 1) = ∑ l, (M i l).coeff j * L l k at h
  rwa [mul_comm]

/-- For a polynomial matrix satisfying `M' = M L`, translation by a square-zero
parameter multiplies its value on the right by `1 + t L`.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem matrixPolynomial_eval_add_squareZero {B D : Type*} [CommRing B] [CommRing D]
    [Algebra B D] {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial B))
    (L : Matrix (Fin n) (Fin n) B)
    (hder : M.map Polynomial.derivative = M * L.map Polynomial.C)
    (s t : D) (ht : t ^ 2 = 0) :
    M.map (Polynomial.aeval (s + t) : Polynomial B →ₐ[B] D) =
      M.map (Polynomial.aeval s : Polynomial B →ₐ[B] D) *
        (1 + t • (algebraMap B D).mapMatrix L) := by
  let E := (Polynomial.aeval s : Polynomial B →ₐ[B] D).toRingHom
  have hC : E.mapMatrix (L.map Polynomial.C) = (algebraMap B D).mapMatrix L := by
    ext i k
    exact Polynomial.aeval_C _ _
  have he := congrArg E.mapMatrix hder
  rw [map_mul, hC] at he
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  apply Matrix.ext
  intro i k
  change (M i k).aeval (s + t) = (M i k).aeval s +
    t * (E.mapMatrix M * (algebraMap B D).mapMatrix L) i k
  rw [Polynomial.aeval_add_of_sq_eq_zero _ _ _ ht]
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) D ↦ A i k) he
  change (Polynomial.derivative (M i k)).aeval s = _ at h
  rw [h]
  ring

/-- A normalized polynomial solution of `M' = M L` carries addition of
parameters to multiplication of matrices.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem matrixPolynomial_eval_add {B : Type*} [CommRing B] [Algebra ℝ B]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial B)) (L : Matrix (Fin n) (Fin n) B)
    (hzero : M.map (fun p ↦ p.coeff 0) = 1)
    (hder : M.map Polynomial.derivative = M * L.map Polynomial.C) (s t : B) :
    M.map (fun p ↦ p.eval (s + t)) =
      M.map (fun p ↦ p.eval s) * M.map (fun p ↦ p.eval t) := by
  let τ := (Polynomial.taylorAlgHom s).toRingHom.mapMatrix (m := Fin n)
  let A := (Polynomial.evalRingHom s).mapMatrix M
  let C := (Polynomial.C : B →+* Polynomial B).mapMatrix (m := Fin n)
  have hτ : (τ M).map Polynomial.derivative = τ M * L.map Polynomial.C := by
    have hd := congrArg τ hder
    rw [map_mul] at hd
    have hc : τ (L.map Polynomial.C) = L.map Polynomial.C := by
      apply Matrix.ext
      intro i k
      exact Polynomial.taylor_C s _
    rw [hc] at hd
    refine Eq.trans ?_ hd
    apply Matrix.ext
    intro i k
    change (Polynomial.taylor s (M i k)).derivative = Polynomial.taylor s (M i k).derivative
    simp [Polynomial.taylor_apply, Polynomial.derivative_comp]
  have hCA : (C A * M).map Polynomial.derivative = (C A * M) * L.map Polynomial.C := by
    calc
      _ = C A * M.map Polynomial.derivative := by
        apply Matrix.ext
        intro i k
        change (∑ j, Polynomial.C (A i j) * M j k).derivative =
          ∑ j, Polynomial.C (A i j) * (M j k).derivative
        simp only [Polynomial.derivative_sum, Polynomial.derivative_mul, Polynomial.derivative_C,
          zero_mul, zero_add]
      _ = _ := by rw [hder, Matrix.mul_assoc]
  let e := (Polynomial.evalRingHom (0 : B)).mapMatrix (m := Fin n)
  have hA : e (C A) = A := by
    apply Matrix.ext
    intro i k
    exact Polynomial.eval_C
  have heM : e M = 1 := by
    change M.map (fun p ↦ p.eval 0) = 1
    simpa only [Polynomial.coeff_zero_eq_eval_zero] using hzero
  have hinit : (τ M).map (fun p ↦ p.coeff 0) = (C A * M).map (fun p ↦ p.coeff 0) := by
    have hleft : (τ M).map (fun p ↦ p.coeff 0) = A := by
      ext i k
      exact Polynomial.taylor_coeff_zero _ _
    rw [hleft]
    change A = (C A * M).map (fun p ↦ p.coeff 0)
    simp_rw [Polynomial.coeff_zero_eq_eval_zero]
    change A = e (C A * M)
    rw [map_mul, hA, heM, mul_one]
  have h := congrArg (Polynomial.evalRingHom t).mapMatrix
    (matrixPolynomial_eq_of_derivative (τ M) (C A * M) L hinit hτ hCA)
  rw [map_mul] at h
  have hc : (Polynomial.evalRingHom t).mapMatrix (C A) = A := by
    ext i k
    exact Polynomial.eval_C
  rw [hc] at h
  refine Eq.trans ?_ h
  apply Matrix.ext
  intro i k
  change (M i k).eval (s + t) = (Polynomial.taylor s (M i k)).eval t
  rw [Polynomial.taylor_eval, add_comm]

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexEvenCliffordExtension
import Mathlib.Algebra.Group.Nat.Even

/-! The normalized Clifford volume and the half-spin signs in Table 6. -/

noncomputable section

open CliffordAlgebra Module
open scoped BigOperators

namespace Langlands.RealCoveringGroups

/-- In dimension $2r$ the exponent of the volume phase, plus $r$,
is $2r(r+1)$. -/
theorem cliffordMonomialSquareExponent_even_add (r : ℕ) :
    cliffordMonomialSquareExponent (2*r) + r = 2*(r*(r+1)) := by
  have hs (j : ℕ) : cliffordMonomialSquareExponent (j+1) =
      cliffordMonomialSquareExponent j + (j+1) := by
    unfold cliffordMonomialSquareExponent
    rw [Finset.sum_range_succ]
  induction r with
  | zero => norm_num [cliffordMonomialSquareExponent]
  | succ r ih =>
    change cliffordMonomialSquareExponent (2*(r+1)) + (r+1) = 2*((r+1)*(r+1+1))
    rw [show 2*(r+1) = (2*r+1)+1 by omega, hs, hs]
    calc
      _ = cliffordMonomialSquareExponent (2*r) + r + (4*r+4) := by ring
      _ = _ := by rw [ih]; ring

/-- The normalization of the complex volume cancels exactly the
phase in the consecutive-half-turn description of the type A label. -/
theorem typeB_evenSpinVolume_phase (r : ℕ) :
    Complex.I ^ cliffordMonomialSquareExponent (2*r) *
      ((-1 : ℂ)^r * (-Complex.I)^r) = 1 := by
  have hi : (-1 : ℂ)^r * (-Complex.I)^r = Complex.I^r := by
    rw [← mul_pow]
    simp
  rw [hi, ← pow_add, cliffordMonomialSquareExponent_even_add, pow_mul, pow_two,
    Complex.I_mul_I]
  exact (Nat.even_mul_succ_self r).neg_one_pow

/-- In middle exterior degree the square of the Clifford–Hodge
phase is the square of the Hodge operator. -/
theorem typeB_middleHodgePhase_sq (m : ℕ) :
    let a := Complex.I ^ cliffordMonomialSquareExponent (2*m) *
      (-1 : ℂ) ^ cliffordMonomialSquareExponent m
    a * a = (-1 : ℂ)^m := by
  let l := cliffordMonomialSquareExponent (2*m)
  let r := cliffordMonomialSquareExponent m
  change (Complex.I^l * (-1 : ℂ)^r) * (Complex.I^l * (-1 : ℂ)^r) = (-1 : ℂ)^m
  have h (j : ℕ) : (-1 : ℂ)^j * (-1 : ℂ)^j = 1 := by
    rw [← mul_pow]
    norm_num
  have hI : Complex.I^l * Complex.I^l = (-1 : ℂ)^l := by
    rw [← mul_pow, Complex.I_mul_I]
  have hphase : (-1 : ℂ)^l * (-1 : ℂ)^m = 1 := by
    change (-1 : ℂ)^cliffordMonomialSquareExponent (2*m) * (-1 : ℂ)^m = 1
    rw [← pow_add, cliffordMonomialSquareExponent_even_add, pow_mul]
    norm_num
  calc
    _ = (Complex.I^l * Complex.I^l) * ((-1 : ℂ)^r * (-1 : ℂ)^r) := by ring
    _ = (-1 : ℂ)^l := by rw [hI, h, mul_one]
    _ = ((-1 : ℂ)^l * (-1 : ℂ)^m) * (-1 : ℂ)^m := by rw [mul_assoc, h, mul_one]
    _ = (-1 : ℂ)^m := by rw [hphase, one_mul]

/-- The Hodge eigenvalue determined by either source chirality has
the square required for the middle exterior summand. -/
theorem typeB_middleHodgeEigenvalue_sq (m : ℕ) (ε : ℂ) (hε : ε * ε = 1) :
    let a := Complex.I ^ cliffordMonomialSquareExponent (2*m) *
      (-1 : ℂ) ^ cliffordMonomialSquareExponent m
    (ε / a) * (ε / a) = (-1 : ℂ)^m := by
  intro a
  have ha : a * a = (-1 : ℂ)^m := typeB_middleHodgePhase_sq m
  have h₀ : (-1 : ℂ)^m ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [div_mul_div_comm, hε, ha, div_eq_iff h₀, ← mul_pow]
  norm_num

variable {J X : Type*} [Fintype J] [LinearOrder J]
  [AddCommGroup X] [Module ℂ X]

local notation "w" => fun _ : J ↦ (-1 : ℝ)
local notation "Qᵣ" => QuadraticMap.weightedSumSquares ℝ w
local notation "Q꜀" => QuadraticMap.weightedSumSquares ℂ (fun j : J ↦ (w j : ℂ))
local notation "bᵣ" => Pi.basisFun ℝ J
local notation "b꜀" => Pi.basisFun ℂ J
local notation "Cl₀" => CliffordAlgebra.even Q꜀

private local instance : Algebra ℝ (Module.End ℂ X) := Algebra.compHom _ Complex.ofRealHom

/-- In even dimension the normalized volume, as an element of the
even algebra. -/
def typeBEvenNormalizedVolume
    (hComplex : ∀ i j, i ≠ j → (Q꜀).IsOrtho (b꜀ i) (b꜀ j)) (he : Even (Fintype.card J)) : Cl₀ :=
  (Complex.I ^ cliffordMonomialSquareExponent (Fintype.card J)) •
    complexCliffordOrderedEvenBasis Q꜀ b꜀ hComplex ⟨Finset.univ, by simpa only [Finset.card_univ] using he⟩

@[simp] theorem typeBEvenNormalizedVolume_val
    (hComplex : ∀ i j, i ≠ j → (Q꜀).IsOrtho (b꜀ i) (b꜀ j)) (he : Even (Fintype.card J)) :
    (typeBEvenNormalizedVolume hComplex he).val = normalizedCoordinateCliffordVolume Q꜀ b꜀ := by
  change _ • (complexCliffordOrderedEvenBasis Q꜀ b꜀ hComplex
    ⟨Finset.univ, by simpa only [Finset.card_univ] using he⟩).val = _
  rw [complexCliffordOrderedEvenBasis_val]
  rfl

/-- If the real volume character has the phase obtained from the
consecutive half rotations, its extension takes the normalized volume
to the scalar equal to the last-coordinate sign. -/
theorem typeBEvenNormalizedVolume_character
    (hᵣ : ∀ i j, i ≠ j → (Qᵣ).IsOrtho (bᵣ i) (bᵣ j))
    (hComplex : ∀ i j, i ≠ j → (Q꜀).IsOrtho (b꜀ i) (b꜀ j))
    (r : ℕ) (hr : Fintype.card J = 2*r) (η : ℂ)
    (F : CliffordAlgebra.even Qᵣ →ₐ[ℝ] Module.End ℂ X)
    (G : Cl₀ →ₐ[ℂ] Module.End ℂ X)
    (hG : ∀ x, G (complexifyCoordinateEvenClifford w x) = F x) :
    let he : Even (Fintype.card J) := ⟨r, by omega⟩
    let a : {a : Finset J // Even a.card} := ⟨Finset.univ, by simpa only [Finset.card_univ] using he⟩
    F (cliffordOrderedEvenBasis Qᵣ bᵣ hᵣ a) =
      ((-1 : ℂ)^r * (-Complex.I)^r * η) • (1 : Module.End ℂ X) →
    G (typeBEvenNormalizedVolume hComplex he) = η • (1 : Module.End ℂ X) := by
  intro he a hF
  unfold typeBEvenNormalizedVolume
  change G (_ • complexCliffordOrderedEvenBasis Q꜀ b꜀ hComplex a) = _
  rw [map_smul, ← complexifyCoordinateEvenClifford_basis w hᵣ hComplex a, hG, hF,
    smul_smul, hr, ← mul_assoc, typeB_evenSpinVolume_phase, one_mul]

end Langlands.RealCoveringGroups


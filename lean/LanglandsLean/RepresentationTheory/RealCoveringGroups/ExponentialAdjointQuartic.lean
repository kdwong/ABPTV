import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.ExponentialAdjointCubic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Conjugation by an exponential on the adjoint frequencies one and three -/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private theorem exp_conj_eq_of_adjoint_square (Y X : A) (c : ℝ) (hc : c ≠ 0)
    (hX : let T := LinearMap.mulLeft ℝ Y - LinearMap.mulRight ℝ Y
          T (T X) = -(c ^ 2) • X) (t : ℝ) :
    let T := LinearMap.mulLeft ℝ Y - LinearMap.mulRight ℝ Y
    NormedSpace.exp (t • Y) * X * NormedSpace.exp ((-t) • Y) =
      Real.cos (c * t) • X + (Real.sin (c * t) / c) • T X := by
  let T := LinearMap.mulLeft ℝ Y - LinearMap.mulRight ℝ Y
  let Z := c⁻¹ • Y
  let S := LinearMap.mulLeft ℝ Z - LinearMap.mulRight ℝ Z
  change T (T X) = -(c ^ 2) • X at hX
  have hS (W : A) : S W = c⁻¹ • T W := by
    change (c⁻¹ • Y) * W - W * (c⁻¹ • Y) = c⁻¹ • (Y * W - W * Y)
    rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  have hS2 : S (S X) = -X := by
    rw [hS (S X), hS X, map_smul, hX]
    simp only [smul_smul]
    rw [show c⁻¹ * (c⁻¹ * -(c ^ 2)) = -1 by field_simp, neg_one_smul]
  have hS3 : S (S (S X)) = -S X := by rw [hS2, map_neg]
  have h := exp_conj_eq_of_adjoint_cubic Z X hS3 (c * t)
  change NormedSpace.exp ((c * t) • Z) * X * NormedSpace.exp ((-(c * t)) • Z) =
    X + Real.sin (c * t) • S X + (1 - Real.cos (c * t)) • S (S X) at h
  have hpos : (c * t) • Z = t • Y := by
    dsimp only [Z]
    rw [smul_smul, show (c * t) * c⁻¹ = t by field_simp]
  have hneg : (-(c * t)) • Z = (-t) • Y := by simp only [neg_smul, hpos]
  rw [hpos, hneg, hS2, hS X] at h
  change _ = Real.cos (c * t) • X + (Real.sin (c * t) / c) • T X
  rw [h, smul_smul, div_eq_mul_inv]
  module

/-- The adjoint equation with squared frequencies one and nine gives the
two sine and cosine formulas on the corresponding summands of the vector.

Blueprint: unitary_shimura.quartic_compact_adjoint
-/
theorem exp_conj_eq_of_adjoint_quartic (Y X : A)
    (hX : let T := LinearMap.mulLeft ℝ Y - LinearMap.mulRight ℝ Y
          T (T (T (T X))) + (10 : ℝ) • T (T X) + (9 : ℝ) • X = 0) (t : ℝ) :
    let T := LinearMap.mulLeft ℝ Y - LinearMap.mulRight ℝ Y
    let U := (1 / 8 : ℝ) • (T (T X) + (9 : ℝ) • X)
    let W := (-1 / 8 : ℝ) • (T (T X) + X)
    NormedSpace.exp (t • Y) * X * NormedSpace.exp ((-t) • Y) =
      (Real.cos t • U + Real.sin t • T U) +
        (Real.cos (3 * t) • W + (Real.sin (3 * t) / 3) • T W) := by
  let T := LinearMap.mulLeft ℝ Y - LinearMap.mulRight ℝ Y
  let U := (1 / 8 : ℝ) • (T (T X) + (9 : ℝ) • X)
  let W := (-1 / 8 : ℝ) • (T (T X) + X)
  change T (T (T (T X))) + (10 : ℝ) • T (T X) + (9 : ℝ) • X = 0 at hX
  have h4 : T (T (T (T X))) = -((10 : ℝ) • T (T X) + (9 : ℝ) • X) :=
    eq_neg_of_add_eq_zero_left (by rwa [← add_assoc])
  have hsum : U + W = X := by dsimp only [U, W]; module
  have hU : T (T U) = -U := by
    dsimp only [U]
    simp only [map_smul, map_add, h4]
    module
  have hW : T (T W) = -(9 : ℝ) • W := by
    dsimp only [W]
    simp only [map_smul, map_add, h4]
    module
  have h₁ : T (T U) = -(1 : ℝ) ^ 2 • U := by simpa using hU
  have h₃ : T (T W) = -(3 : ℝ) ^ 2 • W := by
    rw [show (3 : ℝ) ^ 2 = 9 by norm_num]
    exact hW
  have h₁' := exp_conj_eq_of_adjoint_square Y U 1 one_ne_zero h₁ t
  have h₃' := exp_conj_eq_of_adjoint_square Y W 3 (by norm_num) h₃ t
  change _ = (Real.cos t • U + Real.sin t • T U) +
    (Real.cos (3 * t) • W + (Real.sin (3 * t) / 3) • T W)
  calc
    NormedSpace.exp (t • Y) * X * NormedSpace.exp ((-t) • Y) =
        NormedSpace.exp (t • Y) * U * NormedSpace.exp ((-t) • Y) +
          NormedSpace.exp (t • Y) * W * NormedSpace.exp ((-t) • Y) := by
      rw [← hsum, mul_add, add_mul]
    _ = _ := by rw [h₁', h₃', one_mul, div_one]

/-- At a quarter period, the quartic adjoint equation gives a cubic
polynomial for the action of the rotation.

Blueprint: unitary_shimura.quartic_compact_adjoint
-/
theorem exp_conj_pi_div_two_eq_of_adjoint_quartic (Y X : A)
    (hX : let T := LinearMap.mulLeft ℝ Y - LinearMap.mulRight ℝ Y
          T (T (T (T X))) + (10 : ℝ) • T (T X) + (9 : ℝ) • X = 0) :
    let T := LinearMap.mulLeft ℝ Y - LinearMap.mulRight ℝ Y
    let t := Real.pi / 2
    NormedSpace.exp (t • Y) * X * NormedSpace.exp ((-t) • Y) =
      (1 / 6 : ℝ) • (T (T (T X)) + (7 : ℝ) • T X) := by
  let T := LinearMap.mulLeft ℝ Y - LinearMap.mulRight ℝ Y
  let U := (1 / 8 : ℝ) • (T (T X) + (9 : ℝ) • X)
  let W := (-1 / 8 : ℝ) • (T (T X) + X)
  let t := Real.pi / 2
  have h := exp_conj_eq_of_adjoint_quartic Y X hX t
  change _ = (Real.cos t • U + Real.sin t • T U) +
    (Real.cos (3 * t) • W + (Real.sin (3 * t) / 3) • T W) at h
  have ht : 3 * t = Real.pi + t := by dsimp [t]; ring
  change _ = (1 / 6 : ℝ) • (T (T (T X)) + (7 : ℝ) • T X)
  rw [h, ht, Real.sin_add, Real.cos_add]
  simp only [t, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
  dsimp only [U, W]
  simp only [map_smul, map_add]
  module

/-- At a half period, the action is minus the identity on the quartic
adjoint summand.

Blueprint: unitary_shimura.quartic_compact_adjoint
-/
theorem exp_conj_pi_eq_neg_of_adjoint_quartic (Y X : A)
    (hX : let T := LinearMap.mulLeft ℝ Y - LinearMap.mulRight ℝ Y
          T (T (T (T X))) + (10 : ℝ) • T (T X) + (9 : ℝ) • X = 0) :
    NormedSpace.exp (Real.pi • Y) * X * NormedSpace.exp ((-Real.pi) • Y) = -X := by
  have h := exp_conj_eq_of_adjoint_quartic Y X hX Real.pi
  dsimp only at h
  rw [h, show 3 * Real.pi = 2 * Real.pi + Real.pi by ring, Real.sin_add, Real.cos_add]
  simp only [Real.sin_pi, Real.cos_pi, Real.sin_two_pi, Real.cos_two_pi]
  module

end Langlands.RealCoveringGroups

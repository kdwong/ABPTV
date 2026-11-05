import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-! # Conjugation by an exponential under a cubic adjoint identity -/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

set_option backward.isDefEq.respectTransparency false in
private theorem eq_exp_conj_of_hasDerivAt_lie (Y : A) (F : ℝ → A)
    (hF : ∀ t, HasDerivAt F (Y * F t - F t * Y) t) (t : ℝ) :
    F t = NormedSpace.exp (t • Y) * F 0 * NormedSpace.exp ((-t) • Y) := by
  let G (s : ℝ) := NormedSpace.exp (s • (-Y)) * F s * NormedSpace.exp (s • Y)
  have hG (s : ℝ) : HasDerivAt G 0 s := by
    have hd := ((hasDerivAt_exp_smul_const (-Y) s).mul (hF s)).mul
      (hasDerivAt_exp_smul_const' Y s)
    let U := NormedSpace.exp (s • (-Y))
    let V := NormedSpace.exp (s • Y)
    change HasDerivAt G
      ((U * (-Y) * F s + U * (Y * F s - F s * Y)) * V + U * F s * (Y * V)) s at hd
    have hz : (U * (-Y) * F s + U * (Y * F s - F s * Y)) * V +
        U * F s * (Y * V) = 0 := by noncomm_ring
    rwa [hz] at hd
  have he := is_const_of_deriv_eq_zero (fun s ↦ (hG s).differentiableAt)
    (fun s ↦ (hG s).deriv) t 0
  have hconst : G t = F 0 := by simpa only [G, zero_smul, NormedSpace.exp_zero, one_mul, mul_one] using he
  have hinv : NormedSpace.exp (t • Y) * NormedSpace.exp (t • (-Y)) = 1 := by
    rw [smul_neg, ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
      (Commute.refl (t • Y)).neg_right
      ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _),
      add_neg_cancel, NormedSpace.exp_zero]
  calc
    F t = (NormedSpace.exp (t • Y) * NormedSpace.exp (t • (-Y))) * F t *
        (NormedSpace.exp (t • Y) * NormedSpace.exp (t • (-Y))) := by
      rw [hinv, one_mul, mul_one]
    _ = NormedSpace.exp (t • Y) * G t * NormedSpace.exp (t • (-Y)) := by
      simp only [G, mul_assoc]
    _ = _ := by rw [hconst, smul_neg, neg_smul]

set_option backward.isDefEq.respectTransparency false in
/-- Under the cubic adjoint identity on a vector, conjugation by the
exponential is given by the sine and cosine formula on that vector.

Blueprint: unitary_shimura.long_root_compact_adjoint
-/
theorem exp_conj_eq_of_adjoint_cubic (Y X : A)
    (hc : let T := LinearMap.mulLeft ℝ Y - LinearMap.mulRight ℝ Y
          T (T (T X)) = -T X) (t : ℝ) :
    let T := LinearMap.mulLeft ℝ Y - LinearMap.mulRight ℝ Y
    NormedSpace.exp (t • Y) * X * NormedSpace.exp ((-t) • Y) =
      X + Real.sin t • T X + (1 - Real.cos t) • T (T X) := by
  let T := LinearMap.mulLeft ℝ Y - LinearMap.mulRight ℝ Y
  change T (T (T X)) = -T X at hc
  let F (s : ℝ) := X + Real.sin s • T X + (1 - Real.cos s) • T (T X)
  have hcomm (s : ℝ) : T (F s) = Real.cos s • T X + Real.sin s • T (T X) := by
    change T (X + Real.sin s • T X + (1 - Real.cos s) • T (T X)) = _
    rw [map_add, map_add, map_smul, map_smul, hc, smul_neg]
    module
  have hF (s : ℝ) : HasDerivAt F (Y * F s - F s * Y) s := by
    change HasDerivAt F (T (F s)) s
    rw [hcomm]
    have hcos : HasDerivAt (fun u : ℝ ↦ 1 - Real.cos u) (Real.sin s) s := by
      simpa only [neg_neg] using (Real.hasDerivAt_cos s).const_sub (1 : ℝ)
    have hd := ((hasDerivAt_const (x := s) X).add ((Real.hasDerivAt_sin s).smul_const (T X))).add
      (hcos.smul_const (T (T X)))
    change HasDerivAt F (0 + Real.cos s • T X + Real.sin s • T (T X)) s at hd
    simpa only [zero_add] using hd
  have h0 : F 0 = X := by simp [F]
  simpa only [h0, F] using (eq_exp_conj_of_hasDerivAt_lie Y F hF t).symm

end Langlands.RealCoveringGroups

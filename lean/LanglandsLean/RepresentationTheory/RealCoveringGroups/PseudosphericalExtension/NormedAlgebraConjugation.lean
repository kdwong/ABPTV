import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Conjugation in a complex normed algebra

## Knowledge base

The geometric prerequisites of Proposition 5.2.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private def mulLeft (a : A) : A →L[ℂ] A := ContinuousLinearMap.mul ℂ A a

private def mulRight (a : A) : A →L[ℂ] A := (ContinuousLinearMap.mul ℂ A).flip a

/-- The commutator representation on a complex normed algebra. -/
def continuousCommutator : A →ₗ⁅ℂ⁆ (A →L[ℂ] A) where
  toLinearMap := ((ContinuousLinearMap.mul ℂ A).toLinearMap -
    (ContinuousLinearMap.mul ℂ A).flip.toLinearMap)
  map_lie' := by
    intro x y
    ext z
    change (x * y - y * x) * z - z * (x * y - y * x) =
      x * (y * z - z * y) - (y * z - z * y) * x -
        (y * (x * z - z * x) - (x * z - z * x) * y)
    noncomm_ring

omit [CompleteSpace A] in
theorem continuousCommutator_apply (a x : A) :
    continuousCommutator a x = a * x - x * a := rfl

/-- Conjugation by units as an invertible complex linear operator. -/
def continuousUnitsConjugation : Aˣ →* (A →L[ℂ] A)ˣ where
  toFun u :=
    { val := mulLeft ↑u * mulRight ↑u⁻¹
      inv := mulLeft ↑u⁻¹ * mulRight ↑u
      val_inv := by
        ext x
        change (↑u : A) * (↑u⁻¹ * (x * ↑u) * ↑u⁻¹) = x
        simp [mul_assoc]
      inv_val := by
        ext x
        change (↑u⁻¹ : A) * (↑u * (x * ↑u⁻¹) * ↑u) = x
        simp [mul_assoc] }
  map_one' := by
    apply Units.ext
    ext x
    change 1 * (x * 1) = x
    simp
  map_mul' u v := by
    apply Units.ext
    ext x
    change ((↑u : A) * ↑v) * (x * (↑v⁻¹ * ↑u⁻¹)) =
      ↑u * (↑v * (x * ↑v⁻¹) * ↑u⁻¹)
    simp only [mul_assoc]

omit [CompleteSpace A] in
theorem continuousUnitsConjugation_apply (u : Aˣ) (x : A) :
    (↑(continuousUnitsConjugation u) : A →L[ℂ] A) x = (↑u : A) * x * ↑u⁻¹ := by
  change (↑u : A) * (x * ↑u⁻¹) = _
  rw [mul_assoc]

theorem continuous_continuousUnitsConjugation :
    Continuous (continuousUnitsConjugation (A := A)) := by
  apply Units.isOpenEmbedding_val.continuous_iff.mpr
  exact ((ContinuousLinearMap.mul ℂ A).continuous.comp Units.continuous_val).mul
    ((ContinuousLinearMap.mul ℂ A).flip.continuous.comp (Units.continuous_val.comp continuous_inv))

/-- Conjugation transports the commutator to the conjugated element. -/
theorem continuousCommutator_conjugation (u : Aˣ) (a : A) :
    (↑(continuousUnitsConjugation u⁻¹) : A →L[ℂ] A) *
        continuousCommutator a * ↑(continuousUnitsConjugation u) =
      continuousCommutator ((↑u⁻¹ : A) * a * ↑u) := by
  ext x
  simp only [mul_apply_eq_comp, continuousUnitsConjugation_apply,
    continuousCommutator_apply, inv_inv, mul_sub, sub_mul, mul_assoc]
  simp only [← mul_assoc, Units.inv_mul, one_mul, mul_one]

/-- Conjugation by an algebra exponential is the operator exponential of
the commutator. -/
theorem continuousUnitsConjugation_exp (a : A) (u : Aˣ) (hu : (↑u : A) = NormedSpace.exp a) :
    (↑(continuousUnitsConjugation u) : A →L[ℂ] A) = NormedSpace.exp (continuousCommutator a) := by
  let c (t : ℝ) := mulLeft (NormedSpace.exp (t • a)) * mulRight (NormedSpace.exp (t • (-a)))
  have c0 : c 0 = 1 := by
    ext x
    change NormedSpace.exp ((0 : ℝ) • a) * (x * NormedSpace.exp ((0 : ℝ) • (-a))) = x
    simp [NormedSpace.exp_zero]
  have ce (t : ℝ) :
      ∃ v : Aˣ, (↑v : A) = NormedSpace.exp (t • a) ∧
        c t = (↑(continuousUnitsConjugation v) : A →L[ℂ] A) := by
    let v : Aˣ :=
      { val := NormedSpace.exp (t • a)
        inv := NormedSpace.exp (t • (-a))
        val_inv := by
          rw [smul_neg, ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
            (Commute.refl (t • a)).neg_right
            ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
            ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _),
            add_neg_cancel, NormedSpace.exp_zero]
        inv_val := by
          rw [smul_neg, ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
            (Commute.refl (t • a)).neg_left
            ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
            ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _),
            neg_add_cancel, NormedSpace.exp_zero] }
    exact ⟨v, rfl, rfl⟩
  have cm (s t : ℝ) : c (s + t) = c s * c t := by
    obtain ⟨u, hu, hcu⟩ := ce s
    obtain ⟨v, hv, hcv⟩ := ce t
    obtain ⟨w, hw, hcw⟩ := ce (s + t)
    have h : w = u * v := by
      apply Units.ext
      rw [Units.val_mul, hw, hu, hv, add_smul]
      exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
        (((Commute.refl a).smul_left s).smul_right t)
        ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
        ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
    rw [hcw, hcu, hcv, h, map_mul, Units.val_mul]
  have hder (x : A) : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • x)) x 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const x (0 : ℝ)
  have hl : HasDerivAt (fun t : ℝ ↦ mulLeft (NormedSpace.exp (t • a))) (mulLeft a) 0 :=
    ((ContinuousLinearMap.mul ℂ A).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hder a)
  have hr : HasDerivAt (fun t : ℝ ↦ mulRight (NormedSpace.exp (t • (-a)))) (mulRight (-a)) 0 :=
    ((ContinuousLinearMap.mul ℂ A).flip.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hder (-a))
  have hd : HasDerivAt c (continuousCommutator a) 0 := by
    apply (hl.mul hr).congr_deriv
    ext x
    change a * (x * NormedSpace.exp ((0 : ℝ) • (-a))) +
      NormedSpace.exp ((0 : ℝ) • a) * (x * -a) = a * x - x * a
    simp [NormedSpace.exp_zero, sub_eq_add_neg]
  have h := oneParameter_algebra_eq_exp c (continuousCommutator a) c0 cm hd 1
  rw [one_smul] at h
  obtain ⟨v, hv, hcv⟩ := ce 1
  have huv : u = v := by
    apply Units.ext
    rw [hu, hv, one_smul]
  rw [huv, ← hcv, h]


end Langlands.RealCoveringGroups

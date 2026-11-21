import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianForms
import Mathlib.Algebra.Lie.UniversalEnveloping

/-! # A positive Casimir eigenvalue forces a negative noncompact direction -/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {𝔤 A B : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype A] [Fintype B]

/-- The signed sum of squares attached to the two families of
directions in a Cartan decomposition.

Blueprint: unitary_shimura.spherical_casimir_obstruction
-/
def cartanSignedQuadraticElement (X : A → 𝔤) (Y : B → 𝔤) :
    UniversalEnvelopingAlgebra ℝ 𝔤 :=
  (∑ j, (UniversalEnvelopingAlgebra.ι ℝ (Y j)) ^ 2) -
    ∑ i, (UniversalEnvelopingAlgebra.ι ℝ (X i)) ^ 2

set_option backward.isDefEq.respectTransparency false in
/-- If the signed quadratic element has positive eigenvalue on a
positive vector killed by the compact directions, one of its images
under the noncompact directions has negative Hermitian length.

Blueprint: unitary_shimura.spherical_casimir_obstruction
-/
theorem exists_negative_cartan_direction_of_positive_quadraticElement
    {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V]
    (ρ : Representation ℂ K V) (d : 𝔤 →ₗ⁅ℝ⁆ Module.End ℂ V)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hH : IsInvariantHermitianForm ρ d H)
    (X : A → 𝔤) (Y : B → 𝔤) (v : V) (hv : 0 < (H v v).re)
    (a : ℝ) (ha : 0 < a) (hX : ∀ i, d (X i) v = 0)
    (hΩ : UniversalEnvelopingAlgebra.lift ℝ d (cartanSignedQuadraticElement X Y) v =
      (a : ℂ) • v) :
    ∃ j, (H (d (Y j) v) (d (Y j) v)).re < 0 := by
  have hsum : (∑ j, d (Y j) (d (Y j) v)) = (a : ℂ) • v := by
    simpa only [cartanSignedQuadraticElement, map_sub, map_sum, map_pow, map_mul,
      UniversalEnvelopingAlgebra.lift_ι_apply, LinearMap.sub_apply, LinearMap.sum_apply,
      pow_two, Module.End.mul_apply, hX, map_zero, Finset.sum_const_zero, sub_zero] using hΩ
  have he (j : B) : (H v (d (Y j) (d (Y j) v))).re =
      -(H (d (Y j) v) (d (Y j) v)).re := by
    have h := congrArg Complex.re (hH.2.2 (Y j) v (d (Y j) v))
    simp only [Complex.add_re, Complex.zero_re] at h
    linarith
  have hr : (∑ j, (H v (d (Y j) (d (Y j) v))).re) = a * (H v v).re := by
    have h := congrArg (fun u : V ↦ (H v u).re) hsum
    simpa only [map_sum, map_smul, Complex.re_sum, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h
  by_contra! hn
  have hnonpos : (∑ j, (H v (d (Y j) (d (Y j) v))).re) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    rw [he]
    exact neg_nonpos.mpr (hn j)
  rw [hr] at hnonpos
  exact (not_le_of_gt (mul_pos ha hv)) hnonpos

end Langlands.RealCoveringGroups

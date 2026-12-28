import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CasimirDifference
import Mathlib.Tactic.Module
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.BigOperators

/-! # The commutator of the compact Casimir with the noncompact action -/

noncomputable section

namespace Langlands.HarishChandra.Casimir

variable {ι W V : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup V] [Module ℝ V] {Y : ι → Module.End ℝ W}
  {Z : ι → Module.End ℝ V} {P : ι → W →ₗ[ℝ] V} {a : ι → ι → ι → ℝ}
  {R : ι → ι → ℝ}

/-- Commuting the negative sum of squares past a noncompact generator.

Blueprint: harish_chandra.square_action
-/
theorem square_action
    (hc : ∀ i j x, Z i (P j x) = P j (Y i x) + ∑ k, a i j k • P k x)
    (hR : ∀ j l, R j l = -(∑ i, ∑ k, a i j k * a i k l)) (j : ι) (x : W) :
    laplacian Z (P j x) - P j (laplacian Y x) =
      (∑ i, ∑ k, (-2 * a i j k) • P k (Y i x)) + ∑ l, R j l • P l x := by
  have hi (i) : -(Z i (Z i (P j x))) + P j (Y i (Y i x)) =
      (∑ k, (-2 * a i j k) • P k (Y i x)) +
        ∑ k, ∑ l, (-(a i j k * a i k l)) • P l x := by
    rw [hc, map_add, hc, map_sum]
    simp only [map_smul, hc, smul_add, Finset.smul_sum, smul_smul,
      Finset.sum_add_distrib, neg_smul, Finset.sum_neg_distrib]
    have h : (∑ k, (-2 * a i j k) • P k (Y i x)) =
        (-2 : ℝ) • ∑ k, a i j k • P k (Y i x) := by
      simp only [Finset.smul_sum, smul_smul]
    rw [h]
    module
  have hr : (∑ l, R j l • P l x) =
      ∑ i, ∑ k, ∑ l, (-(a i j k * a i k l)) • P l x := by
    simp only [hR, neg_smul, Finset.sum_smul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
  rw [hr, ← Finset.sum_add_distrib]
  simp only [← hi, Finset.sum_add_distrib, laplacian, LinearMap.neg_apply,
    LinearMap.sum_apply, Module.End.mul_apply, map_neg, map_sum, Finset.sum_neg_distrib,
    sub_neg_eq_add]

/-- The negative sum of squares of skew matrices is symmetric.

Blueprint: harish_chandra.square_action
-/
theorem coefficient_symmetric
    (ha : ∀ i j k, a i j k = -a i k j)
    (hR : ∀ j l, R j l = -(∑ i, ∑ k, a i j k * a i k l)) (j l : ι) :
    R j l = R l j := by
  rw [hR, hR]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [ha i j k, ha i k l, neg_mul_neg, mul_comm]

end Langlands.HarishChandra.Casimir

import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CasimirDifference
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Orthogonality for the compact Casimir difference -/

noncomputable section

open RealInnerProductSpace

namespace Langlands.HarishChandra.Casimir

variable {ι W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable [Fintype ι] {A : ι → ι → ι → ℝ} {R : ι → ι → ℝ}
  {D : ι → Module.End ℝ W} {t : ℝ}

/-- Skew symmetry of the compact actions gives symmetry of the difference.

Blueprint: harish_chandra.symmetric_difference
-/
theorem difference_symmetric
    (hA : ∀ i j k, A i j k = -A i k j) (hR : ∀ j k, R j k = R k j)
    (hs : ∀ i x y, ⟪x, D i y⟫ = -⟪D i x, y⟫) (t : ℝ) (F G : ι → W) :
    (∑ j, ⟪difference A R D t F j, G j⟫) = ∑ j, ⟪F j, difference A R D t G j⟫ := by
  simp only [difference, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, inner_add_right,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hA i k j, hs, neg_mul, mul_neg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hR k j]

/-- Distinct eigenvalues of the difference give orthogonal lists.

Blueprint: harish_chandra.symmetric_difference
-/
theorem difference_orthogonal
    (hA : ∀ i j k, A i j k = -A i k j) (hR : ∀ j k, R j k = R k j)
    (hs : ∀ i x y, ⟪x, D i y⟫ = -⟪D i x, y⟫) {F G : ι → W} {r s : ℝ}
    (hr : difference A R D t F = r • F) (hs' : difference A R D t G = s • G)
    (hne : r ≠ s) : (∑ j, ⟪F j, G j⟫) = 0 := by
  have h := difference_symmetric hA hR hs t F G
  rw [hr,hs'] at h
  simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right, ← Finset.mul_sum] at h
  exact (mul_eq_zero.mp (show (r - s) * (∑ j, ⟪F j, G j⟫) = 0 by
    rw [sub_mul,h, sub_self])).resolve_left (sub_ne_zero.mpr hne)

end Langlands.HarishChandra.Casimir

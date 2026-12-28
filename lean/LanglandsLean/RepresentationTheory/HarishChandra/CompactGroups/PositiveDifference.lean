import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SymmetricDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Nonnegative spectrum and the first three moments -/

noncomputable section

open RealInnerProductSpace

namespace Langlands.HarishChandra.Casimir

variable {ι W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable [Fintype ι] {A : ι → ι → ι → ℝ} {R : ι → ι → ℝ}
  {D : ι → Module.End ℝ W} {F : ι → W} {t : ℝ}
variable {J : Type*} {s : Finset J} {r : J → ℝ} {f : J → ι → W}

/-- The quadratic form is nonnegative on a sum of nonnegative eigenspaces.

Blueprint: harish_chandra.positive_difference
-/
theorem sum_nonnegative
    (hA : ∀ i j k, A i j k = -A i k j) (hR : ∀ j k, R j k = R k j)
    (hs : ∀ i x y, ⟪x, D i y⟫ = -⟪D i x, y⟫)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hi : Set.InjOn r s)
    (he : ∀ i ∈ s, difference A R D t (f i) = r i • f i) :
    0 ≤ ∑ j, ⟪(∑ i ∈ s, f i) j, difference A R D t (∑ i ∈ s, f i) j⟫ := by
  classical
  simp only [Finset.sum_apply, sum_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun i h ↦ ?_
  rw [← difference_symmetric hA hR hs, he i h]
  simp only [Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum]
  refine mul_nonneg (hr i h) ?_
  simp only [Finset.sum_apply, inner_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i h]
  · exact Finset.sum_nonneg (fun k _ ↦ by rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _)
  intro k hk hki
  exact difference_orthogonal hA hR hs (he i h) (he k hk) (fun e ↦ hki (hi hk h e.symm))

/-- Positivity on the plane spanned by the vector and its image.

Blueprint: harish_chandra.positive_difference
-/
theorem moment_positivity
    (hA : ∀ i j k, A i j k = -A i k j) (hR : ∀ j k, R j k = R k j)
    (hs : ∀ i x y, ⟪x, D i y⟫ = -⟪D i x, y⟫)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hi : Set.InjOn r s)
    (he : ∀ i ∈ s, difference A R D t (f i) = r i • f i)
    (hF : F = ∑ i ∈ s, f i) {G : ι → W} (hG : G = difference A R D t F)
    (x y : ℝ) :
    0 ≤ (∑ j, ⟪F j, G j⟫) * x^2 + 2 * (∑ j, ‖G j‖^2) * x * y +
        (∑ j, ⟪G j, difference A R D t G j⟫) * y^2 := by
  let v (i : J) := (x + y * r i) • f i
  have hv (i) (h : i ∈ s) : difference A R D t (v i) = r i • v i := by
    unfold v
    rw [map_smul, he i h, smul_comm]
  have hxy : x • F + y • G = ∑ i ∈ s, v i := by
    rw [hG,hF,map_sum,Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i h ↦ by rw [he i h, ← mul_smul, ← add_smul]
  have hp := sum_nonnegative hA hR hs hr hi hv
  rw [← hxy, map_add, map_smul, map_smul, ← hG] at hp
  have hh := difference_symmetric hA hR hs t F G
  rw [← hG] at hh
  simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum, ← hh,
    real_inner_self_eq_norm_sq] at hp
  linarith only [hp]

end Langlands.HarishChandra.Casimir

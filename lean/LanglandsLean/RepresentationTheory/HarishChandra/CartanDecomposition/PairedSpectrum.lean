import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Singular directions of a self-adjoint map interchanging two subspaces -/

noncomputable section

open scoped InnerProductSpace Classical
open Module NormedSpace

namespace Langlands.HarishChandra.Casimir

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (U W : Submodule ℝ V) (D : V →ₗ[ℝ] V)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1800000 in
/-- Diagonalize the square on the first summand and recover the paired directions.

Blueprint: harish_chandra.paired_spectrum
-/
theorem paired_spectrum (hd : D.IsSymmetric)
    (hu : ∀ z ∈ U, D z ∈ W) (hw : ∀ v ∈ W, D v ∈ U) :
    ∃ (n : ℕ) (Z X : Fin n → V) (s : Fin n → ℝ),
      (∀ i, Z i ∈ U) ∧ Orthonormal ℝ Z ∧
      (∀ z ∈ U, ∑ i, ⟪Z i,z⟫_ℝ • Z i = z) ∧
      (∀ i, X i ∈ W) ∧ (∀ i, 0 ≤ s i) ∧
      (∀ i, D (Z i) = -s i • X i) ∧ (∀ i, D (X i) = -s i • Z i) ∧
      (∀ i, s i = 0 → X i = 0) ∧ (∀ i, 0 < s i → ‖X i‖ = 1) ∧
      (∀ i j, i ≠ j → ⟪X i,X j⟫_ℝ = 0) ∧
      ∀ v ∈ W, D (v - ∑ i, ⟪X i,v⟫_ℝ • X i) = 0 := by
  let T : U →ₗ[ℝ] U := (D.comp D).restrict fun z hz ↦ hw _ (hu z hz)
  have ht : T.IsSymmetric := by
    intro z y
    change ⟪D (D z),y.val⟫_ℝ = ⟪z.val,D (D y)⟫_ℝ
    rw [hd _ _,hd _ _]
  let n := finrank ℝ U
  let B : OrthonormalBasis (Fin n) ℝ U := ht.eigenvectorBasis rfl
  let Z (i : Fin n) : V := B i
  have hZ (i j) : ⟪Z i,Z j⟫_ℝ = if i = j then 1 else 0 := B.inner_eq_ite i j
  have hex (z) (hz : z ∈ U) : ∑ i, ⟪Z i,z⟫_ℝ • Z i = z := by
    have h := congrArg U.subtype (B.sum_repr' ⟨z,hz⟩)
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h
  let s (i) := ‖D (Z i)‖
  let X (i) := -NormedSpace.normalize (D (Z i))
  have he (i) : D (D (Z i)) = (s i * s i) • Z i := by
    let r : ℝ := ht.eigenvalues (n := n) rfl i
    have he : D (D (Z i)) = r • Z i :=
      congrArg Subtype.val (ht.apply_eigenvectorBasis (n := n) rfl i)
    have hr : s i * s i = r := by
      unfold s
      rw [← real_inner_self_eq_norm_mul_norm,hd _ _,he,real_inner_smul_right,
        hZ,if_pos rfl,mul_one]
    rw [hr,he]
  have h₁ (i) : D (Z i) = -s i • X i := by
    unfold X s
    rw [neg_smul,smul_neg,neg_neg,norm_smul_normalize]
  have h₂ (i) : D (X i) = -s i • Z i := by
    change D (-((s i)⁻¹ • D (Z i))) = _
    rw [map_neg,map_smul,he,smul_smul,neg_smul]
    by_cases hs : s i = 0
    · simp [hs]
    rw [inv_mul_cancel_left₀ hs]
  refine ⟨n,Z,X,s,fun i ↦ (B i).property,orthonormal_iff_ite.mpr hZ,hex,
    fun i ↦ W.neg_mem (W.smul_mem _ (hu _ (B i).property)),
    fun i ↦ norm_nonneg _,h₁,h₂,fun i h ↦ ?_,fun i h ↦ ?_,fun i j hij ↦ ?_,fun v hv ↦ ?_⟩
  · simp only [X,norm_eq_zero.mp h,normalize_zero_eq_zero,neg_zero]
  · rw [show X i = -NormedSpace.normalize (D (Z i)) from rfl,norm_neg]
    exact norm_normalize (norm_pos_iff.mp h)
  · have h : ⟪D (Z i),D (Z j)⟫_ℝ = 0 := by
      rw [hd _ _,he,real_inner_smul_right,hZ,if_neg hij,mul_zero]
    simp only [X,NormedSpace.normalize,inner_neg_left,inner_neg_right,neg_neg,
      real_inner_smul_left,real_inner_smul_right,h,mul_zero]
  rw [map_sub,sub_eq_zero,map_sum]
  refine (hex _ (hw v hv)).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← hd _ _,h₁,real_inner_smul_left,map_smul,h₂,smul_smul,mul_comm]

end Langlands.HarishChandra.Casimir

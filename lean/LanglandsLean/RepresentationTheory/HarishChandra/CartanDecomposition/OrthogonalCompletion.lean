import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.PairedSpectrum

/-! # Completing the noncompact directions by vectors in the kernel -/

noncomputable section

open scoped InnerProductSpace Classical
open Module NormedSpace

namespace Langlands.HarishChandra.Casimir

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (W : Submodule ℝ V) (D : V →ₗ[ℝ] V)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1500000 in
/-- The kernel contributes the distinguished real direction and its orthogonal complement.

Blueprint: harish_chandra.orthogonal_completion
-/
theorem orthogonal_completion (hd : D.IsSymmetric) {H : V} (hw : H ∈ W) (hz : D H = 0)
    {I : Type*} [Fintype I] (X : I → V) (hx : ∀ i, X i ∈ W) (hr : ∀ i, X i ∈ D.range)
    (hp : ∀ v ∈ W, D (v - ∑ i, ⟪X i,v⟫_ℝ • X i) = 0) :
    let h := NormedSpace.normalize H
    ∃ (m : ℕ) (Y : Fin m → V), Orthonormal ℝ Y ∧
      (∀ j, Y j ∈ W ∧ D (Y j) = 0 ∧ ⟪h,Y j⟫_ℝ = 0) ∧
      ∀ v ∈ W, (∑ i, ⟪X i,v⟫_ℝ • X i) + (∑ j, ⟪Y j,v⟫_ℝ • Y j) + ⟪h,v⟫_ℝ • h = v := by
  intro h
  let S := W ⊓ LinearMap.ker D ⊓ LinearMap.ker (innerₗ V h)
  let m := finrank ℝ S
  let B := stdOrthonormalBasis ℝ S
  let Y (j : Fin m) : V := B j
  have hy (j) : Y j ∈ W ∧ D (Y j) = 0 ∧ ⟪h,Y j⟫_ℝ = 0 :=
    ⟨(B j).property.1.1,(B j).property.1.2,(B j).property.2⟩
  have hh : D h = 0 := by unfold h NormedSpace.normalize;rw [map_smul,hz,smul_zero]
  have ht (z : V) (he : D z = 0) (v : V) : ⟪z,∑ i, ⟪X i,v⟫_ℝ • X i⟫_ℝ = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨x,hx⟩ := hr i
    rw [real_inner_smul_right,← hx,← hd _ _,he,inner_zero_left,mul_zero]
  refine ⟨m,Y,orthonormal_iff_ite.mpr (fun i j ↦ B.inner_eq_ite i j),hy,fun v hv ↦ ?_⟩
  let w := v - (∑ i, ⟪X i,v⟫_ℝ • X i) - ⟪h,v⟫_ℝ • h
  have hs : w ∈ S := by
    refine ⟨⟨W.sub_mem (W.sub_mem hv (W.sum_mem fun i _ ↦ W.smul_mem _ (hx i)))
      (W.smul_mem _ (W.smul_mem _ hw)),?_⟩,?_⟩
    · change D w = 0
      unfold w
      rw [map_sub,hp v hv,map_smul,hh,smul_zero,sub_zero]
    change ⟪h,w⟫_ℝ = 0
    unfold w
    rw [inner_sub_right,inner_sub_right,ht h hh v,sub_zero,real_inner_smul_right]
    by_cases he : H = 0
    · simp [h,he]
    rw [real_inner_self_eq_norm_sq,show ‖h‖ = 1 from norm_normalize he,one_pow,mul_one,sub_self]
  have he : ∑ j, ⟪Y j,v⟫_ℝ • Y j = w := by
    have ha := congrArg S.subtype (B.sum_repr' ⟨w,hs⟩)
    rw [map_sum] at ha
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) ha
    rw [map_smul]
    change _ = ⟪Y j,w⟫_ℝ • Y j
    have h₀ : ⟪Y j,h⟫_ℝ = 0 := by rw [real_inner_comm,(hy j).2.2]
    unfold w
    rw [inner_sub_right,inner_sub_right,ht _ (hy j).2.1,real_inner_smul_right,h₀,
      mul_zero,sub_zero,sub_zero]
  rw [he]
  unfold w
  rw [add_assoc,sub_add_cancel,add_comm,sub_add_cancel]

end Langlands.HarishChandra.Casimir

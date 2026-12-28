import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.DirectionBound
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.DualSquares
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # A test vector controlled by its coefficient at the identity -/

noncomputable section

open Module RealInnerProductSpace

namespace Langlands.HarishChandra.Casimir

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2400000 in
/-- Simultaneous control of a complex coefficient and its first derivatives.

Blueprint: harish_chandra.test_vector
-/
theorem test_vector {V J L : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [Fintype J] (B : InnerProductSpace.Core ℝ (Dual ℝ V)) (A : L → End ℝ V)
    (D : J → End ℝ V) (hi : ∀ k x y, B.inner ((A k).dualMap x) ((A k).dualMap y) = B.inner x y)
    (hs : ∀ i x y, B.inner x ((D i).dualMap y) = -B.inner ((D i).dualMap x) y)
    {c b : ℝ} (hd : ∀ v, laplacian D v = c • v) (hb : c ≤ b)
    (q : V →ₗ[ℝ] ℂ) (hq : q ≠ 0) :
    ∃ v, q v ≠ 0 ∧ (∀ k, ‖q (A k v)‖ ≤ 2 * ‖q v‖) ∧
      ∀ k i, ‖q (D i (A k v))‖ ≤ (1 + Real.sqrt b) * (2 * ‖q v‖) := by
  classical
  let : InnerProductSpace.Core ℝ (Dual ℝ V) := B
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := Dual ℝ V)
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (Dual ℝ V))
  let x := Complex.reLm.comp q
  let y := Complex.imLm.comp q
  obtain ⟨t,hx,hy,ht⟩ : ∃ t : Dual ℝ V, ‖x‖ ≤ ‖t‖ ∧ ‖y‖ ≤ ‖t‖ ∧ ∀ v, t v ≤ ‖q v‖ := by
    rcases le_total ‖x‖ ‖y‖ with h | h
    · exact ⟨y,h,le_rfl,fun v ↦ (le_abs_self _).trans (Complex.abs_im_le_norm (q v))⟩
    exact ⟨x,le_rfl,h,fun v ↦ (le_abs_self _).trans (Complex.abs_re_le_norm (q v))⟩
  have hn : 0 < ‖t‖ := by
    by_contra! h
    have hx₀ := norm_le_zero_iff.mp (hx.trans h)
    have hy₀ := norm_le_zero_iff.mp (hy.trans h)
    exact hq (LinearMap.ext fun v ↦ Complex.ext (LinearMap.congr_fun hx₀ v)
      (LinearMap.congr_fun hy₀ v))
  let f : Dual ℝ (Dual ℝ V) :=
    ⟨⟨fun u ↦ ⟪u,t⟫,fun u w ↦ inner_add_left _ _ _⟩,fun r u ↦ real_inner_smul_left _ _ _⟩
  let v := (Module.evalEquiv ℝ V).symm f
  have hv (u : Dual ℝ V) : u v = ⟪u,t⟫ := Module.apply_evalEquiv_symm_apply ℝ V u f
  have he : ‖t‖ * ‖t‖ ≤ ‖q v‖ := by
    rw [← pow_two,← real_inner_self_eq_norm_sq,← hv]
    exact ht v
  have hu (k) (u : Dual ℝ V) : |u (A k v)| ≤ ‖u‖ * ‖t‖ := by
    have ha : ‖(A k).dualMap u‖ = ‖u‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      exact hi k u u
    rw [← LinearMap.dualMap_apply,hv]
    exact (abs_real_inner_le_norm _ _).trans (by rw [ha])
  have hd' (i : J) (u : Dual ℝ V) : ‖(D i).dualMap u‖ ≤ Real.sqrt b * ‖u‖ := by
    let T (j) := (D j).dualMap
    have ht' : ∀ j x y, ⟪x,T j y⟫ = -⟪T j x,y⟫ := hs
    have he' (x) : T i x = ∑ j, (if j = i then (1:ℝ) else 0) • T j x := by simp
    have hs' (j : J) : |if j = i then (1:ℝ) else 0| = if j = i then (1:ℝ) else 0 := by
      split <;> simp
    simpa [hs',T] using direction_norm ht' (dual_scalar hd) hb
      (fun j ↦ if j = i then 1 else 0) he' u
  have h₁ (k) (u : Dual ℝ V) (h : ‖u‖ ≤ ‖t‖) : |u (A k v)| ≤ ‖q v‖ :=
    (hu k u).trans ((mul_le_mul_of_nonneg_right h hn.le).trans he)
  have h₂ (k i) (u : Dual ℝ V) (h : ‖u‖ ≤ ‖t‖) :
      |u (D i (A k v))| ≤ (1 + Real.sqrt b) * ‖q v‖ := by
    refine (hu k ((D i).dualMap u)).trans ?_
    rw [add_mul,one_mul]
    refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
    refine (mul_le_mul_of_nonneg_right (hd' i u) hn.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h hn.le).trans he)
      (Real.sqrt_nonneg _)
  refine ⟨v,norm_pos_iff.mp ((mul_pos hn hn).trans_le he),fun k ↦ ?_,fun k i ↦ ?_⟩
  · rw [two_mul]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h₁ k x hx) (h₁ k y hy))
  rw [two_mul,mul_add]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h₂ k i x hx) (h₂ k i y hy))

end Langlands.HarishChandra.Casimir

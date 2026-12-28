import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Orthogonal action on directions with zero entries -/

noncomputable section

open scoped InnerProductSpace Classical

namespace Langlands.HarishChandra.Casimir

variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype I]
  (U : Submodule ℝ V) (Z : I → V)

set_option maxHeartbeats 1100000 in
/-- Extend the orthogonal action on the span by the identity on the zero indices.

Blueprint: harish_chandra.real_frame_action
-/
theorem real_frame_action (hz : ∀ i, Z i ∈ U)
    (ho : ∀ i, Z i ≠ 0 → ∀ j, ⟪Z i,Z j⟫_ℝ = if i = j then 1 else 0)
    (he : ∀ z ∈ U, ∑ i, ⟪Z i,z⟫_ℝ • Z i = z)
    (T : V → V) (h₀ : T 0 = 0) (ht : ∀ z ∈ U, T z ∈ U)
    (hs : ∀ z ∈ U, ∃ y ∈ U, T y = z)
    (hi : ∀ x ∈ U, ∀ y ∈ U, ⟪T x,T y⟫_ℝ = ⟪x,y⟫_ℝ) :
    let c := fun i j ↦ if Z j = 0 then (if i = j then (1:ℝ) else 0) else ⟪Z j,T (Z i)⟫_ℝ
    (∀ j l, ∑ i, c i j * c i l = if j = l then 1 else 0) ∧
    ∀ i, T (Z i) = ∑ j, c i j • Z j := by
  intro c
  constructor
  · intro j l
    by_cases hj : Z j = 0
    · by_cases hl : Z l = 0
      · simp [c,hj,hl,eq_comm]
      have hn : j ≠ l := by rintro rfl;exact hl hj
      simp [c,hj,hl,h₀,hn]
    by_cases hl : Z l = 0
    · have hn : j ≠ l := by rintro rfl;exact hj hl
      simp [c,hl,hj,mul_ite,h₀,hn]
    obtain ⟨x,hx,hj'⟩ := hs _ (hz j)
    obtain ⟨y,hy,hl'⟩ := hs _ (hz l)
    have ha (i) : c i j = ⟪Z i,x⟫_ℝ := by
      unfold c
      rw [if_neg hj,← hj',hi _ hx _ (hz i),real_inner_comm]
    have hb (i) : c i l = ⟪Z i,y⟫_ℝ := by
      unfold c
      rw [if_neg hl,← hl',hi _ hy _ (hz i),real_inner_comm]
    have h := congrArg (fun v ↦ ⟪v,y⟫_ℝ) (he x hx)
    simp only [sum_inner,real_inner_smul_left] at h
    simp only [ha,hb]
    rw [h,← hi _ hx _ hy,hj',hl',ho j hj]
  intro i
  refine (he _ (ht _ (hz i))).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  by_cases hj : Z j = 0 <;> simp [c,hj]

end Langlands.HarishChandra.Casimir

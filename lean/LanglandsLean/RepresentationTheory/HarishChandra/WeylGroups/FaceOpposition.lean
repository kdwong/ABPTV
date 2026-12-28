import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedOpposition
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedSemisimple
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeCentralizers

/-! # Opposition for two gradings with the same signs -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {a : l}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {p q : Type*} [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  {A : Splitting e p} {B : Splitting e q}

variable {V I : Type*} [AddCommGroup V] [Module ℝ V]
  {D : V →ₗ[ℝ] g} {γ : I → Dual ℝ V}

set_option maxHeartbeats 1600000 in
/-- Changing the grading within a relatively open face preserves both projection graphs.

Blueprint: harish_chandra.face_opposition
-/
theorem HasRelativeWeights.face_opposition (h : HasRelativeWeights D γ)
    {x y : V} {b : l} (hx : D x = e.b a) (hy : D y = e.b b)
    (he : ∀ i, (γ i x = 0 ∧ γ i y = 0) ∨ 0 < γ i x * γ i y)
    (ho : Opposite A B a) (hf : ∀ k, Q.adjoint k b = b) : Opposite A B b := by
  have hz (i) : γ i x = 0 ↔ γ i y = 0 := by
    rcases he i with ⟨h₁,h₂⟩ | h₁
    · exact iff_of_true h₁ h₂
    exact iff_of_false (left_ne_zero_of_mul h₁.ne') (right_ne_zero_of_mul h₁.ne')
  have hc (X) : ⁅e.b b,X⁆ = 0 ↔ ∃ Z, X = e.b Z := by
    rw [← hy,← h.centralizer_iff hz,hx,ho.centralizer]
  have hp {v w : V} (hs : ∀ i, (γ i v = 0 ∧ γ i w = 0) ∨ 0 < γ i v * γ i w) :
      positivePart (D v) = positivePart (D w) := by
    exact le_antisymm (h.positive_mono fun i ↦ (hs i).imp_left And.left)
      (h.positive_mono fun i ↦ (hs i).imp And.right fun h' ↦ by rwa [mul_comm])
  refine graded_opposition hf (fun Z ↦ e.faithful ?_) (fun X hX ↦ ?_)
    (by rw [← hy];exact h.real_spectrum y) (fun X Y ↦ ?_) (fun X Y ↦ ?_)
  · rw [e.b.map_lie,map_zero,hc]
    exact ⟨Z,rfl⟩
  · obtain ⟨Z,hZ⟩ := (hc X).mp hX
    exact ⟨Z,hZ.symm⟩
  · rw [ho.isGradedBy,← hx,← hy,hp he]
  · have hm : positivePart (D (-x)) = positivePart (D (-y)) := by
      refine hp fun i ↦ ?_
      simpa only [map_neg,neg_eq_zero,neg_mul_neg] using he i
    rw [map_neg,map_neg,hx,hy] at hm
    rw [ho.symm.isGradedBy,map_neg,map_neg,hm]

end Langlands.HarishChandra.Parabolic

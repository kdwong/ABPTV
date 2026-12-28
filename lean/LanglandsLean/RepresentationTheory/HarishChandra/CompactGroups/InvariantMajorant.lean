import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactMajorant
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactRealForm

/-! # Combining regular equations of a compact subset -/

noncomputable section

open MeasureTheory Set Module Langlands.RealCoveringGroups
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Jacquet.CompactRealForm

variable {K J : Type*} [Group K] [Fintype J] {G : ComplexAffineGroup K}
  {Z : J → G.Lie} (M : CompactRealForm G Z)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1300000 in
/-- A finite nonnegative combination is a strict majorant wherever needed.

Blueprint: harish_chandra.invariant_majorant
-/
theorem invariant_majorant (z : K) (T : Set M.L) (F : M.L → ℝ) (hf : Continuous F)
    (ht : ∀ k ∈ T, 0 < F k)
    (h : ∀ k ∉ T, ∃ p : G.Coord, (∀ x, G.point (z*x) p = G.point x p) ∧ G.point 1 p = 0 ∧
      (∀ y, (G.point (M.a y) p).im = 0 ∧ 0 ≤ (G.point (M.a y) p).re) ∧
      0 < (G.point (M.a k) p).re) :
    ∃ p : G.Coord, (∀ x, G.point (z*x) p = G.point x p) ∧ G.point 1 p = 0 ∧
      (∀ y, (G.point (M.a y) p).im = 0 ∧ 0 ≤ (G.point (M.a y) p).re) ∧
      ∀ k, 0 < F k + (G.point (M.a k) p).re := by
  classical
  choose p hz he hn hp using fun k : ↥(Tᶜ) ↦ h k.val k.property
  let Q := {k | F k ≤ 0}
  have hc : IsCompact Q := (isClosed_le hf continuous_const).isCompact
  let f (i : ↥(Tᶜ)) (k) := (G.point (M.a k) (p i)).re
  have hh (x) (hx : x ∈ Q) : ∃ i, 0 < f i x := by
    have hxt : x ∉ T := fun hT ↦ not_lt_of_ge hx (ht x hT)
    exact ⟨⟨x,hxt⟩,hp ⟨x,hxt⟩⟩
  obtain ⟨s,hs⟩ := compact_majorant hc (fun k ↦ -F k) hf.neg f
    (fun i ↦ Complex.continuous_re.comp (M.continuous (p i))) (fun i k _ ↦ (hn i k).2) hh
  let P : G.Coord := ∑ a ∈ s, (a.2 : G.Coord) * p a.1
  have hr (k) : (G.point (M.a k) P).re = ∑ a ∈ s, (a.2 : ℝ) * f a.1 k := by
    simp only [P,map_sum,map_mul,map_natCast,Complex.re_sum,Complex.mul_re,
      Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,f]
  have hl (k) : 0 ≤ (G.point (M.a k) P).re := by
    rw [hr]
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (hn _ k).2
  refine ⟨P,fun x ↦ ?_,?_,fun k ↦ ⟨?_,hl k⟩,fun k ↦ ?_⟩
  · simp only [P,map_sum,map_mul,map_natCast,hz]
  · simp only [P,map_sum,map_mul,he,mul_zero,Finset.sum_const_zero]
  · simp only [P,map_sum,map_mul,map_natCast,Complex.im_sum,Complex.mul_im,
      Complex.natCast_im,fun i ↦ (hn i k).1,mul_zero,zero_mul,add_zero,Finset.sum_const_zero]
  · rcases le_or_gt (F k) 0 with h₀|h₀
    · rw [hr]
      have hlt := hs k h₀
      exact (neg_lt_iff_pos_add'.mp hlt)
    exact add_pos_of_pos_of_nonneg h₀ (hl k)

end Langlands.HarishChandra.Jacquet.CompactRealForm

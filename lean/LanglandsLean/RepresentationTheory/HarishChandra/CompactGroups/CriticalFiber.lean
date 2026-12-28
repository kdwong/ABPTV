import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactMajorant
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactAccretive

/-! # A critical point on a compact common zero set -/

noncomputable section

open Set

namespace Langlands.HarishChandra.Jacquet

variable {L I : Type*} [TopologicalSpace L] [CompactSpace L]

/-- A critical point on a fibre cut out by functions constant to first order.

Blueprint: harish_chandra.critical_fiber
-/
theorem critical_fiber (e : L) (p : I → L → ℝ) (F D : L → ℝ)
    (hc : ∀ i, Continuous (p i)) (hp : ∀ i x, 0 ≤ p i x) (he : ∀ i, p i e = 0)
    (hf : Continuous F) (hd : Continuous D) (h₀ : F e = 0)
    (h : ∀ x, ∃ c : ℝ → L, c 0 = x ∧ HasDerivAt (fun t ↦ F (c t)) (D x) 0 ∧
      ∀ i, HasDerivAt (fun t ↦ p i (c t)) 0 0) :
    ∃ x, (∀ i, p i x = 0) ∧ 0 ≤ F x ∧ D x = 0 := by
  classical
  by_contra hn
  let T := {x | 0 ≤ F x} ∩ {x | D x = 0}
  have ht : IsCompact T :=
    ((isClosed_le continuous_const hf).inter (isClosed_eq hd continuous_const)).isCompact
  let q (a : I × ℕ) (x) := (a.2 : ℝ) * p a.1 x
  have hq (a : I × ℕ) : Continuous (q a) := continuous_const.mul (hc _)
  have hpos (a x) : 0 ≤ q a x := mul_nonneg (Nat.cast_nonneg _) (hp _ _)
  have hh (x) (hx : x ∈ T) : ∃ i, 0 < p i x := by
    have hne : ¬ ∀ i, p i x = 0 := fun hz ↦ hn ⟨x,hz,hx.1,hx.2⟩
    obtain ⟨i,hi⟩ := not_forall.mp hne
    exact ⟨i,(hp i x).lt_of_ne (Ne.symm hi)⟩
  obtain ⟨s,hs⟩ := compact_majorant ht F hf p hc (fun i x _ ↦ hp i x) hh
  let P (x) := ∑ a ∈ s, q a x
  have hcp : Continuous P := continuous_finsetSum s fun a _ ↦ hq a
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn ⟨e,mem_univ _⟩
    (hf.sub hcp).continuousOn
  have hm (y) : F y - P y ≤ F x - P x := hx (mem_univ y)
  have hl : P x ≤ F x := by
    have hy := hm e
    rw [h₀,show P e = 0 by simp [P,q,he],sub_zero] at hy
    exact sub_nonneg.mp hy
  have hx' : D x = 0 := by
    obtain ⟨c,hz,hdc,hpc⟩ := h x
    have hmax : IsLocalMax (fun t ↦ F (c t) - P (c t)) (0 : ℝ) :=
      Filter.Eventually.of_forall fun t ↦ by
        change F (c t) - P (c t) ≤ F (c 0) - P (c 0)
        rw [hz]
        exact hm _
    have ha (a : I × ℕ) : HasDerivAt (fun t ↦ q a (c t)) 0 0 := by
      simpa only [mul_zero] using (hpc a.1).const_mul (a.2 : ℝ)
    have hb : HasDerivAt (fun t ↦ P (c t)) (∑ _a ∈ s, (0 : ℝ)) 0 :=
      HasDerivAt.fun_sum (fun a _ ↦ ha a)
    rw [Finset.sum_const_zero] at hb
    simpa only [sub_zero] using hmax.hasDerivAt_eq_zero (hdc.sub hb)
  have hxT : x ∈ T := ⟨(Finset.sum_nonneg (fun a _ ↦ hpos a x)).trans hl,hx'⟩
  exact (hs x hxT).not_ge hl

end Langlands.HarishChandra.Jacquet

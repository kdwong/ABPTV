import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.ClosedPoint
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactMajorant
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactRealForm

/-! # Regular separation of a compact set and its translate -/

noncomputable section

open MeasureTheory Set Module Langlands.RealCoveringGroups
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Jacquet.CompactRealForm

variable {K J : Type*} [Group K] [Fintype J] {G : ComplexAffineGroup K}
  {Z : J → G.Lie} (M : CompactRealForm G Z)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Conjugation of a regular function on a translate of the compact form.

Blueprint: harish_chandra.separating_translate
-/
theorem translated_square (z : K) (f : G.Coord) :
    ∃ g, ∀ k, G.point (z * M.a k) g = conj (G.point (z * M.a k) f) := by
  obtain ⟨b,hb,_⟩ := Orbit.invariant_value G 0 f z
  obtain ⟨c,hc⟩ := M.conjugate b
  obtain ⟨g,hg,_⟩ := Orbit.invariant_value G 0 c z⁻¹
  refine ⟨g,fun k ↦ ?_⟩
  have h : G.point (M.a k) c = conj (G.point (M.a k) b) :=
    DFunLike.congr_fun hc k
  rw [hg,inv_mul_cancel_left,h,hb]

variable {H : Type*} [Group H] {A : ComplexAffineGroup H}

set_option maxHeartbeats 1500000 in
/-- A single regular difference is positive on the compact set.

Blueprint: harish_chandra.separating_translate
-/
theorem separating_translate (j : GroupEmbedding A G) (z : K)
    (T : Set M.L) (ht : IsCompact T) (hT : ∀ k ∈ T, M.a k ∈ Set.range j.i)
    (hz : z ∉ Set.range j.i) :
    ∃ f, ∀ k ∈ T, 0 < (G.point (z * M.a k) f - G.point (M.a k) f).re := by
  classical
  let I := {f : G.Coord // j.pull f = 0}
  let p (i : I) (k) := Complex.normSq (G.point (z * M.a k) i.val)
  have hc (i) : Continuous (p i) := by
    obtain ⟨b,hb,_⟩ := Orbit.invariant_value G 0 i.val z
    exact (Complex.continuous_normSq.comp (M.continuous b)).congr fun k ↦
      congrArg Complex.normSq (hb (M.a k))
  have hh (k) (hk : k ∈ T) : ∃ i, 0 < p i k := by
    have hn : z * M.a k ∉ Set.range j.i := by
      rintro ⟨v,hv⟩
      obtain ⟨w,hw⟩ := hT k hk
      exact hz ⟨v*w⁻¹,by rw [map_mul,map_inv,hv,hw,mul_inv_cancel_right]⟩
    rw [j.mem_range] at hn
    push Not at hn
    obtain ⟨f,hf,h⟩ := hn
    exact ⟨⟨f,hf⟩,Complex.normSq_pos.mpr h⟩
  obtain ⟨s,hs⟩ := compact_majorant ht (fun _ ↦ 0) continuous_const p hc
    (fun _ _ _ ↦ Complex.normSq_nonneg _) hh
  choose g hg using fun i : I ↦ M.translated_square z i.val
  refine ⟨∑ a ∈ s, (a.2 : G.Coord) * (a.1.val * g a.1),fun k hk ↦ ?_⟩
  have he (i : I) : G.point (M.a k) i.val = 0 := (j.mem_range _).mp (hT k hk) _ i.property
  rw [map_sum,map_sum,← Finset.sum_sub_distrib,Complex.re_sum]
  apply lt_of_lt_of_eq (hs k hk)
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [map_mul,map_natCast,he,zero_mul,mul_zero,sub_zero,hg,Complex.mul_conj]
  rw [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Complex.ofReal_re]

end Langlands.HarishChandra.Jacquet.CompactRealForm

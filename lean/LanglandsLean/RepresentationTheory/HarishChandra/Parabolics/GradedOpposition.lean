import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedGraph

/-! # Opposite parabolics from the graph of a real grading -/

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

set_option maxHeartbeats 900000 in
/-- Positive ambient eigenvectors lift to the parabolic kernel.

Blueprint: harish_chandra.graded_opposition
-/
theorem Splitting.IsGradedBy.positive (h : A.IsGradedBy a) :
    LinearMap.ker A.r.toLinearMap ≤ Submodule.span ℂ
      {Y : p | A.r Y = 0 ∧ ∃ c : ℝ, 0 < c ∧ ⁅A.t a,Y⁆ = (c : ℂ) • Y} := by
  let U := Submodule.span ℂ {Y : p | A.r Y = 0 ∧ ∃ c : ℝ, 0 < c ∧ ⁅A.t a,Y⁆ = (c : ℂ) • Y}
  have hl : positivePart (e.b a) ≤ U.map A.j.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro X ⟨c,hc,hx⟩
    obtain ⟨Y,rfl,hy⟩ := (h X 0).mpr (by
      rw [map_zero,sub_zero]; exact Submodule.subset_span ⟨c,hc,hx⟩)
    refine ⟨Y,Submodule.subset_span ⟨hy,c,hc,A.injective ?_⟩,rfl⟩
    rw [A.j.map_lie,A.jt,map_smul,hx]
  intro X hx
  have hm := (h.projection X 0).mp hx
  rw [map_zero,sub_zero] at hm
  obtain ⟨Y,hy,hY⟩ := hl hm
  exact (A.injective (show A.j Y = A.j X from hY)) ▸ hy

set_option maxHeartbeats 1000000 in
/-- Two opposite real gradings with the prescribed centralizer give an opposite pair.

Blueprint: harish_chandra.graded_opposition
-/
theorem graded_opposition (hf : ∀ k, Q.adjoint k a = a) (ha : ∀ Z : l, ⁅a,Z⁆ = 0)
    (hz : ∀ X : g, ⁅e.b a,X⁆ = 0 → ∃ Y, e.b Y = X)
    (hd : ⊤ ≤ Submodule.span ℂ {Y : g | ∃ r : ℝ, ⁅e.b a,Y⁆ = (r : ℂ) • Y})
    (hA : A.IsGradedBy a) (hB : B.IsGradedBy (-a)) : Opposite A B a := by
  refine ⟨hf,ha,?_,hA.positive,hB.positive.trans (Submodule.span_mono ?_)⟩
  · let V := LinearMap.range A.j.toLinearMap ⊔ LinearMap.range B.j.toLinearMap
    have hV : ⊤ ≤ V := by
      refine hd.trans (Submodule.span_le.mpr ?_)
      rintro X ⟨c,hX⟩
      rcases lt_trichotomy c 0 with hc|rfl|hc
      · obtain ⟨Y,hY,_⟩ := (hB X 0).mpr (by
          rw [map_zero,sub_zero,map_neg]
          exact Submodule.subset_span ⟨-c,neg_pos.mpr hc,by
            rw [neg_lie,hX,Complex.ofReal_neg,neg_smul]⟩)
        exact Submodule.mem_sup_right (show X ∈ LinearMap.range B.j.toLinearMap from ⟨Y,hY⟩)
      · rw [Complex.ofReal_zero,zero_smul] at hX
        obtain ⟨Y,rfl⟩ := hz X hX
        exact Submodule.mem_sup_left
          (show e.b Y ∈ LinearMap.range A.j.toLinearMap from ⟨A.t Y,A.jt Y⟩)
      obtain ⟨Y,hY,_⟩ := (hA X 0).mpr (by
        rw [map_zero,sub_zero];exact Submodule.subset_span ⟨c,hc,hX⟩)
      exact Submodule.mem_sup_left (show X ∈ LinearMap.range A.j.toLinearMap from ⟨Y,hY⟩)
    intro X
    obtain ⟨_,⟨Y,rfl⟩,_,⟨Z,rfl⟩,he⟩ := Submodule.mem_sup.mp (hV (show X ∈ ⊤ from Submodule.mem_top))
    exact ⟨Y,Z,he.symm⟩
  rintro Y ⟨hy,c,hc,he⟩
  rw [map_neg,neg_lie,neg_eq_iff_eq_neg] at he
  exact ⟨hy,-c,neg_neg_of_pos hc,by rw [he,Complex.ofReal_neg,neg_smul]⟩

end Langlands.HarishChandra.Parabolic

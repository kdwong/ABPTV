import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedGraph

/-! # Nonzero radical of a noncentral real grading -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {a : l}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1100000 in
/-- A reversed grading with zero positive part must be central.

Blueprint: harish_chandra.graded_nontrivial
-/
theorem Splitting.IsGradedBy.nontrivial {p : Type*} [LieRing p] [LieAlgebra ℂ p]
    {A : Splitting e p} (h : A.IsGradedBy a)
    (hd : ⊤ ≤ Submodule.span ℂ {Y : g | ∃ r : ℝ, ⁅e.b a,Y⁆ = (r : ℂ) • Y})
    (θ : g ≃ₗ⁅ℂ⁆ g) (ht : θ (e.b a) = -e.b a)
    (hn : ∃ Y : g, ⁅e.b a,Y⁆ ≠ 0) : ∃ X, A.r X = 0 ∧ X ≠ 0 := by
  by_contra! hz
  have hp (Y : g) (hy : Y ∈ positivePart (e.b a)) : Y = 0 := by
    obtain ⟨Z,rfl,hZ⟩ := (h Y 0).mpr (by rw [map_zero,sub_zero];exact hy)
    rw [hz Z hZ,map_zero]
  have hm : ⊤ ≤ LinearMap.ker (ad ℂ g (e.b a)) := by
    refine hd.trans (Submodule.span_le.mpr ?_)
    rintro Y ⟨c,hc⟩
    change ⁅e.b a,Y⁆ = 0
    rcases lt_trichotomy c 0 with h₀|rfl|h₀
    · have hθ := congrArg θ hc
      rw [θ.map_lie,ht,neg_lie,map_smul,neg_eq_iff_eq_neg] at hθ
      have he := hp (θ Y) (Submodule.subset_span ⟨-c,neg_pos.mpr h₀,by
        rw [hθ,Complex.ofReal_neg,neg_smul]⟩)
      rw [θ.injective (he.trans (map_zero _).symm),lie_zero]
    · rw [hc,Complex.ofReal_zero,zero_smul]
    rw [hp Y (Submodule.subset_span ⟨c,h₀,hc⟩),lie_zero]
  obtain ⟨Y,hY⟩ := hn
  exact hY (hm (show Y ∈ ⊤ from Submodule.mem_top))

end Langlands.HarishChandra.Parabolic

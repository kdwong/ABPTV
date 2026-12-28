import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedCompactSum

/-! # Parabolic splittings obtained from real gradings -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {a : l}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2300000 in
/-- The fixed algebra of a grading-reversing involution provides the compact sum.

Blueprint: harish_chandra.positive_splitting
-/
theorem positive_splitting (e : PairEmbedding Q P)
    (hf : ∀ k, Q.adjoint k a = a) (ha : ∀ Z : l, ⁅a,Z⁆ = 0)
    (hz : ∀ X : g, ⁅e.b a,X⁆ = 0 → ∃ Y, e.b Y = X)
    (hd : ⊤ ≤ Submodule.span ℂ {Y : g | ∃ r : ℝ, ⁅e.b a,Y⁆ = (r : ℂ) • Y})
    (hk : ∀ X U, e.b X = P.embedding U → ∃ Z, e.di Z = U)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X)
    (ht : θ (e.b a) = -e.b a) :
    ∃ S : LieSubalgebra ℂ g, ∃ A : Splitting e S,
      A.j = S.incl ∧
      (∀ X, X ∈ S ↔ ∃ Y, X - e.b Y ∈ positivePart (e.b a)) ∧
      ∀ X : S, ∀ Y, A.r X = Y ↔ (X : g) - e.b Y ∈ positivePart (e.b a) := by
  let N := positivePart (e.b a)
  refine graded_compact_sum e hf ha ?_ ?_
  · let V := N ⊔ LinearMap.range e.b.toLinearMap ⊔ LinearMap.range P.embedding.toLinearMap
    have hV : ⊤ ≤ V := by
      refine hd.trans (Submodule.span_le.mpr ?_)
      rintro X ⟨c,hX⟩
      rcases lt_trichotomy c 0 with hc|rfl|hc
      · have hv : θ X ∈ N := by
          have h := congrArg θ hX
          rw [θ.map_lie,ht,neg_lie,map_smul,neg_eq_iff_eq_neg] at h
          exact Submodule.subset_span ⟨-c,neg_pos.mpr hc,by rw [Complex.ofReal_neg,neg_smul,h]⟩
        obtain ⟨U,hU⟩ := (hθ (X+θ X)).mp (by rw [map_add,hi X,add_comm])
        exact Submodule.mem_sup.mpr ⟨-θ X,Submodule.mem_sup_left (N.neg_mem hv),_,⟨U,hU⟩,by abel⟩
      · rw [Complex.ofReal_zero,zero_smul] at hX
        obtain ⟨Y,rfl⟩ := hz X hX
        exact Submodule.mem_sup_left (Submodule.mem_sup_right ⟨Y,rfl⟩)
      exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨c,hc,hX⟩))
    intro X
    obtain ⟨Y,hY,_,⟨Z,rfl⟩,h⟩ := Submodule.mem_sup.mp (hV (show X ∈ ⊤ from Submodule.mem_top))
    obtain ⟨W,hW,_,⟨U,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hY
    refine ⟨U,Z,?_⟩
    change W + e.b U + P.embedding Z = X at h
    rw [← h,add_sub_cancel_right,add_sub_cancel_right]
    exact hW
  · intro Y U hY
    have h₀ : θ (P.embedding U) = P.embedding U := (hθ _).mpr ⟨U,rfl⟩
    let X := e.b Y
    have hx : ⁅e.b a,X⁆ = 0 := by dsimp [X]; rw [← e.b.map_lie,ha,map_zero]
    have hc : ⁅e.b a,θ X - X⁆ = 0 := by
      have h := congrArg θ hx
      rw [θ.map_lie,ht,neg_lie,map_zero,neg_eq_zero] at h
      rw [lie_sub,h,hx,sub_self]
    have hn := positivePart_map θ.toLieHom hY
    change θ (P.embedding U - X) ∈ positivePart (θ (e.b a)) at hn
    rw [ht,map_sub,h₀] at hn
    have hz' := positivePart_disjoint hY hc (by
      change P.embedding U - X - (θ X - X) ∈ positivePart (-e.b a)
      rw [sub_sub_sub_cancel_right]; exact hn)
    exact hk Y U (sub_eq_zero.mp hz').symm

end Langlands.HarishChandra.Parabolic

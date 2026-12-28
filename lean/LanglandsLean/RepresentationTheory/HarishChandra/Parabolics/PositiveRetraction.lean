import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositivePart

/-! # The canonical projection of a positively graded parabolic -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {a : l}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1300000 in
/-- The sum of a Levi and the positive summand carries its unique Lie projection.

Blueprint: harish_chandra.positive_retraction
-/
theorem positive_retraction (e : PairEmbedding Q P) (ha : ∀ Z : l, ⁅a,Z⁆ = 0) :
    ∃ S : LieSubalgebra ℂ g,
      (∀ X, X ∈ S ↔ ∃ Y, X - e.b Y ∈ positivePart (e.b a)) ∧
      ∃ r : S →ₗ⁅ℂ⁆ l, ∀ X : S, ∀ Y, r X = Y ↔ (X : g) - e.b Y ∈ positivePart (e.b a) := by
  let N := positivePart (e.b a)
  let V := N ⊔ LinearMap.range e.b.toLinearMap
  have hc (X : l) : ⁅e.b a,e.b X⁆ = 0 := by rw [← e.b.map_lie,ha,map_zero]
  have hm (X : g) : X ∈ V ↔ ∃ Y, X - e.b Y ∈ N := by
    constructor
    · intro h
      obtain ⟨v,hv,_,⟨Y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
      exact ⟨Y,by simpa using hv⟩
    rintro ⟨Y,hY⟩
    exact Submodule.mem_sup.mpr ⟨_,hY,_,⟨Y,rfl⟩,sub_add_cancel _ _⟩
  have hl {X Y : g} {x y : l} (hx : X - e.b x ∈ N) (hy : Y - e.b y ∈ N) :
      ⁅X,Y⁆ - e.b ⁅x,y⁆ ∈ N := by
    have h₁ := positivePart_lie (Or.inr hx) hy
    have h₂ := positivePart_lie (Or.inl (hc x)) hy
    have h₃ := positivePart_lie (Or.inl (hc y)) hx
    have h := N.sub_mem (N.add_mem h₁ h₂) h₃
    rw [sub_lie,lie_sub,lie_sub,lie_sub,← lie_skew (e.b y) X,← lie_skew (e.b y) (e.b x)] at h
    rw [e.b.map_lie]
    convert h using 1
    abel
  let S : LieSubalgebra ℂ g :=
    { toSubmodule := V
      lie_mem' := by
        intro X Y hx hy
        obtain ⟨x,hx'⟩ := (hm X).mp hx
        obtain ⟨y,hy'⟩ := (hm Y).mp hy
        exact (hm _).mpr ⟨_,hl hx' hy'⟩ }
  have hh (X : S) := (hm X).mp X.property
  choose R hR using hh
  have he (X : S) (Y : l) : R X = Y ↔ (X : g) - e.b Y ∈ N := by
    constructor
    · rintro rfl; exact hR X
    intro hy
    have ht : e.b (R X - Y) ∈ N := by
      rw [map_sub]
      have h := N.sub_mem hy (hR X)
      rw [sub_sub_sub_cancel_left] at h
      exact h
    have h₀ := positivePart_disjoint ht (hc (R X - Y)) (by rw [sub_self]; exact Submodule.zero_mem _)
    exact sub_eq_zero.mp (e.faithful (h₀.trans (map_zero _).symm))
  refine ⟨S,hm,{ toFun := R, map_add' := ?_, map_smul' := ?_, map_lie' := ?_ },he⟩
  · intro X Y
    apply (he _ _).mpr
    change (X : g) + (Y : g) - e.b (R X + R Y) ∈ N
    rw [map_add,add_sub_add_comm]
    exact N.add_mem (hR X) (hR Y)
  · intro c X
    apply (he _ _).mpr
    change c • (X : g) - e.b (c • R X) ∈ N
    rw [map_smul,← smul_sub]
    exact N.smul_mem _ (hR X)
  · intro X Y
    exact (he _ _).mpr (hl (hR X) (hR Y))

end Langlands.HarishChandra.Parabolic

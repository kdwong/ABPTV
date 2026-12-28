import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedGraph
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GraphInverse

/-! # Composition of the graded Levi projections -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic


variable {K H C g p q b l m : Type*} [Group K] [Group H] [Group C]
  [LieRing g] [LieAlgebra ℂ g]
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing b] [LieAlgebra ℂ b] [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {M : HarishChandraPair C m}
  {e₀ : PairEmbedding M P} {e : PairEmbedding Q P} {e' : PairEmbedding M Q}
  {U : Splitting e₀ p} {A : Splitting e q} {B : Splitting e' b}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1250000 in
/-- Addition of positive summands gives the inverse-image identity with Levi projections.

Blueprint: harish_chandra.positive_inverse
-/
theorem inverse_of_positive_sum {a d : m} {c : l}
    (hi : e₀.i = e.i.comp e'.i) (he : ∀ Y, e₀.b Y = e.b (e'.b Y))
    (hU : U.IsGradedBy a) (hA : A.IsGradedBy c) (hB : B.IsGradedBy d)
    (hs : positivePart (e₀.b a) =
      positivePart (e.b c) ⊔ (positivePart (e'.b d)).map e.b.toLinearMap) :
    IsInverseParabolic U A B := by
  apply inverse_of_graph hi
  intro X Y
  rw [hU,hs,he]
  constructor
  · intro h
    obtain ⟨V,hV,_,⟨W,hW,rfl⟩,heq⟩ := Submodule.mem_sup.mp h
    change V + e.b W = X - e.b (e'.b Y) at heq
    obtain ⟨Z,hZ,hZ'⟩ := (hB (W + e'.b Y) Y).mpr (by rw [add_sub_cancel_right];exact hW)
    have h : X - e.b (W + e'.b Y) ∈ positivePart (e.b c) := by
      rw [map_add,add_comm,← sub_sub,← heq,add_sub_cancel_right]
      exact hV
    obtain ⟨U',h₁,h₂⟩ := (hA X _).mpr h
    exact ⟨U',Z,h₁,h₂.trans hZ.symm,hZ'⟩
  rintro ⟨V,W,rfl,hW,rfl⟩
  have hv := (hA.projection V _).mp hW
  have hw := (hB.projection W _).mp rfl
  refine Submodule.mem_sup.mpr ⟨_,hv,_,⟨_,hw,rfl⟩,?_⟩
  change A.j V - e.b (B.j W) + e.b (B.j W - e'.b (B.r W)) = _
  rw [map_sub]
  abel

end Langlands.HarishChandra.Parabolic

import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RadicalTraceSum

/-! # Projection of the ambient Iwasawa sum to the Levi -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module
open scoped Classical

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a : l}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (ho : Opposite A B a) {U : Submodule ℂ g} {N : Set l}
  (hp : U = Submodule.span ℂ (A.positiveDirections a ∪ e.b '' N))

include ho hp

/-- Lift minimal positive elements with their prescribed Levi projection.

Blueprint: harish_chandra.levi_positive_projection
-/
theorem Opposite.positive_lift_to_parabolic (Y) (hy : Y ∈ U) :
    ∃ W, A.j W = Y ∧ A.r W ∈ Submodule.span ℂ N := by
  rw [hp,Submodule.span_union,← ho.radical_range,show e.b '' N = e.b.toLinearMap '' N from rfl,
    ← Submodule.map_span] at hy
  obtain ⟨_,⟨V,rfl⟩,_,⟨Z,hZ,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
  have hv : A.r V.val = 0 := V.property
  exact ⟨V.val + A.t Z,by rw [map_add,A.jt];rfl,by rw [map_add,hv,A.rt,zero_add];exact hZ⟩

/-- The intersection is the minimal positive part in the Levi.

Blueprint: harish_chandra.levi_positive_projection
-/
theorem Opposite.positive_levi_intersection (Y) :
    e.b Y ∈ U ↔ Y ∈ Submodule.span ℂ N := by
  constructor
  · intro hY
    obtain ⟨W,hw,hW⟩ := ho.positive_lift_to_parabolic hp _ hY
    have he : W = A.t Y := A.injective (hw.trans (A.jt Y).symm)
    rwa [he,A.rt] at hW
  intro hY
  rw [hp,Submodule.span_union,show e.b '' N = e.b.toLinearMap '' N from rfl,
    ← Submodule.map_span]
  exact Submodule.mem_sup_right ⟨Y,hY,rfl⟩

/-- Project a compact intersection after decomposing a Levi element in the ambient sum.

Blueprint: harish_chandra.levi_positive_projection
-/
theorem Opposite.levi_positive_sum (S : Submodule ℂ l)
    (hs : ∀ X : g, ∃ Z ∈ S, ∃ Y ∈ U, ∃ C, X = e.b Z + Y + P.embedding C)
    (X : l) :
    ∃ Z ∈ S, ∃ Y ∈ Submodule.span ℂ N, ∃ C, X = Z + Y + Q.embedding C := by
  obtain ⟨Z,hZ,Y,hY,C,he⟩ := hs (e.b X)
  obtain ⟨W,hw,hW⟩ := ho.positive_lift_to_parabolic hp Y hY
  have hc : A.j (A.t X - (A.t Z + W)) = P.embedding C := by
    rw [map_sub,map_add,A.jt,A.jt,hw,he,add_sub_cancel_left]
  obtain ⟨D,hd,_⟩ := A.intersection _ _ hc
  have hd' := congrArg A.r hd
  rw [A.rt,map_sub,A.rt,map_add,A.rt] at hd'
  exact ⟨Z,hZ,A.r W,hW,D,by rw [hd',add_sub_cancel]⟩

end Langlands.HarishChandra.Parabolic

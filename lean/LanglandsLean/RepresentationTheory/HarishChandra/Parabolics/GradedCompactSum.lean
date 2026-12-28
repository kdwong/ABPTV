import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositiveRetraction

/-! # A graded parabolic with prescribed compact sum and intersection -/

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
/-- The projection on a graded subalgebra is compatible with the compact pair.

Blueprint: harish_chandra.graded_compact_sum
-/
theorem graded_compact_sum (e : PairEmbedding Q P)
    (hf : ∀ k, Q.adjoint k a = a) (ha : ∀ Z : l, ⁅a,Z⁆ = 0)
    (hs : ∀ X, ∃ Y U, X - P.embedding U - e.b Y ∈ positivePart (e.b a))
    (hk : ∀ Y U, P.embedding U - e.b Y ∈ positivePart (e.b a) → ∃ Z, e.di Z = U) :
    ∃ S : LieSubalgebra ℂ g, ∃ A : Splitting e S,
      A.j = S.incl ∧
      (∀ X, X ∈ S ↔ ∃ Y, X - e.b Y ∈ positivePart (e.b a)) ∧
      ∀ X : S, ∀ Y, A.r X = Y ↔ (X : g) - e.b Y ∈ positivePart (e.b a) := by
  obtain ⟨S,hS,r,hr⟩ := positive_retraction e ha
  let N := positivePart (e.b a)
  have he (X : l) : e.b X ∈ S := (hS _).mpr ⟨X,by rw [sub_self]; exact N.zero_mem⟩
  let t : l →ₗ⁅ℂ⁆ S := ⟨e.b.toLinearMap.codRestrict S.toSubmodule he,
    fun {X Y} ↦ Subtype.ext (e.b.map_lie X Y)⟩
  have hm (X : S) : (X : g) - e.b (r X) ∈ N := (hr X _).mp rfl
  refine ⟨S,⟨S.incl,fun _ _ h ↦ Subtype.ext h,r,t,?_,fun _ ↦ rfl,?_,?_,?_⟩,rfl,hS,hr⟩
  · intro X
    apply (hr _ _).mpr
    exact (show e.b X - e.b X ∈ N by rw [sub_self];exact N.zero_mem)
  · intro h Y
    let φ : g →ₗ⁅ℂ⁆ g := ⟨P.adjoint (e.i h),fun {X Y} ↦ P.map_lie (e.i h) X Y⟩
    have h₁ (X : l) : φ (e.b X) = e.b (Q.adjoint h X) := e.equivariant h X
    have h₂ := positivePart_map φ (hm Y)
    rw [map_sub,h₁,h₁,hf] at h₂
    let W : S := ⟨φ Y,(hS _).mpr ⟨_,h₂⟩⟩
    exact ⟨W,rfl,(hr W _).mpr h₂⟩
  · intro X
    obtain ⟨Y,U,h⟩ := hs X
    exact ⟨⟨_,(hS _).mpr ⟨Y,h⟩⟩,U,(sub_add_cancel _ _).symm⟩
  · intro Y U hY
    change (Y : g) = P.embedding U at hY
    obtain ⟨Z,hZ⟩ := hk (r Y) U (by rw [← hY];exact hm Y)
    exact ⟨Z,Subtype.ext (show e.b (Q.embedding Z) = (Y : g) by
      rw [← e.compatible,hZ,hY]),hZ⟩

end Langlands.HarishChandra.Parabolic

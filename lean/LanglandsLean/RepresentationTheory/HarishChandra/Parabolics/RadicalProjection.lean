import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositeDecomposition
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetRoots

/-! # Projection onto a common Levi -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a : l}

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The projection onto the Levi along both radicals.

Blueprint: harish_chandra.radical_projection
-/
theorem Opposite.radical_projection (ho : Opposite A B a) :
    ∃ r : g →ₗ[ℂ] l, (∀ X, r (e.b X) = X) ∧
      (∀ Y ∈ A.positiveDirections a, r Y = 0) ∧
      (∀ Y ∈ B.positiveDirections (-a), r Y = 0) ∧
      ∀ X Y, r ⁅e.b X,Y⁆ = ⁅X,r Y⁆ := by
  obtain ⟨u,hu⟩ := ho.decomposition
  let r := B.r.toLinearMap.comp ((LinearMap.fst ℂ q A.r.ker).comp u.symm.toLinearMap)
  have h (Y : q) (Z : A.r.ker) : r (B.j Y + A.j Z.val) = B.r Y := by
    rw [← hu]
    change B.r (u.symm (u (Y,Z))).1 = _
    rw [u.symm_apply_apply]
  have hb (Y : q) : r (B.j Y) = B.r Y := by
    simpa using h Y 0
  have hl (X) : r (e.b X) = X := by rw [← B.jt,hb,B.rt]
  have ha₀ (Y) (hY : A.r Y = 0) : r (A.j Y) = 0 := by
    simpa using h 0 ⟨Y,hY⟩
  have ha (Y) : r (A.j Y) = A.r Y := by
    have h' := ha₀ (Y - A.t (A.r Y)) (by rw [map_sub,A.rt,sub_self])
    rwa [map_sub,A.jt,map_sub,hl,sub_eq_zero] at h'
  refine ⟨r,hl,?_,?_,?_⟩
  · rintro _ ⟨Y,⟨hY,_⟩,rfl⟩
    exact ha₀ Y hY
  · rintro _ ⟨Y,⟨hY,_⟩,rfl⟩
    exact (hb Y).trans hY
  · intro X U
    obtain ⟨Y,Z,rfl⟩ := ho.sum U
    rw [lie_add,map_add,map_add,ha,hb,lie_add]
    congr 1
    · rw [← A.jt,← A.j.map_lie,ha,A.r.map_lie,A.rt]
    · rw [← B.jt,← B.j.map_lie,hb,B.r.map_lie,B.rt]

end Langlands.HarishChandra.Parabolic

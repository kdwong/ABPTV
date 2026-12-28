import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairConjugation
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicSplitting

/-! # Transport of the parabolic by an element of the compact group -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  (A : Splitting e p) (k : K)

set_option maxHeartbeats 1300000 in
/-- The abstract Levi and its character are retained under the conjugate embedding.

Blueprint: harish_chandra.conjugate_parabolic
-/
def Splitting.conjugate : Splitting ((PairEmbedding.inner P k).comp e) p where
  j := (PairEmbedding.inner P k).b.comp A.j
  injective := (PairEmbedding.inner P k).faithful.comp A.injective
  r := A.r
  t := A.t
  rt := A.rt
  jt := fun X ↦ congrArg (P.adjoint k) (A.jt X)
  stable := fun h Y ↦ by
    obtain ⟨W,h₁,h₂⟩ := A.stable h Y
    exact ⟨W,(congrArg (P.adjoint k) h₁).trans
      ((PairEmbedding.inner P k).equivariant (e.i h) (A.j Y)).symm,h₂⟩
  sum := fun X ↦ by
    obtain ⟨Y,Z,h⟩ := A.sum (P.adjoint k⁻¹ X)
    refine ⟨Y,(PairEmbedding.inner P k).di Z,?_⟩
    rw [(PairEmbedding.inner P k).compatible]
    change X = P.adjoint k (A.j Y) + P.adjoint k (P.embedding Z)
    rw [← map_add,← h,← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
  intersection := fun Y Z h ↦ by
    have he : A.j Y = P.embedding ((PairEmbedding.inner P k⁻¹).di Z) := by
      rw [(PairEmbedding.inner P k⁻¹).compatible,← h]
      change A.j Y = P.adjoint k⁻¹ (P.adjoint k (A.j Y))
      rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
    obtain ⟨U,hU,_⟩ := A.intersection _ _ he
    refine ⟨U,hU,P.injective ?_⟩
    rw [PairEmbedding.compatible]
    change P.adjoint k (e.b (Q.embedding U)) = _
    rw [← A.jt,hU]
    exact h

end Langlands.HarishChandra.Parabolic

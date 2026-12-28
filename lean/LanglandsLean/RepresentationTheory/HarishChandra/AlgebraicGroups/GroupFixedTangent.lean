import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.GroupEmbedding
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Fixed vectors and the differential of a subgroup -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

variable {H K V : Type*} [Group H] [Group K] [AddCommGroup V] [Module ℂ V]
  {A : ComplexAffineGroup H} {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}

/-- Differentiate a coefficient constant on a closed subgroup.

Blueprint: harish_chandra.group_fixed_tangent
-/
theorem GroupEmbedding.fixed_tangent (j : GroupEmbedding A G) (v : V)
    (h : ∀ k, ρ (j.i k) v = v) (Y : A.Lie) {T : End ℂ V}
    (ht : G.HasDifferential ρ (j.di Y) T) : T v = 0 := by
  refine (forall_dual_apply_eq_zero_iff ℂ _).mp fun l ↦ ?_
  obtain ⟨b,hb,hb'⟩ := ht v l
  have he : j.pull b = algebraMap ℂ A.Coord (l v) := by
    refine A.separates fun k ↦ ?_
    rw [j.point,hb,h,AlgHom.commutes,Algebra.algebraMap_self_apply]
  rw [← hb',← j.tangent,he]
  change Coalgebra.counit (R := ℂ) (Y.val (algebraMap ℂ A.Coord (l v))) = 0
  rw [Derivation.map_algebraMap,map_zero]

end Langlands.HarishChandra

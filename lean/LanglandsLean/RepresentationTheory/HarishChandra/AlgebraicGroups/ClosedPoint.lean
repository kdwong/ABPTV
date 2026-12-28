import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.GroupFactor

/-! # The point criterion for membership in a closed subgroup -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

variable {H K : Type*} [Group H] [Group K]
  {A : ComplexAffineGroup H} {B : ComplexAffineGroup K}

/-- A point annihilating the vanishing ideal descends to the closed subgroup.

Blueprint: harish_chandra.closed_point
-/
theorem GroupEmbedding.mem_range (j : GroupEmbedding A B) (k : K) :
    k ∈ Set.range j.i ↔ ∀ f, j.pull f = 0 → B.point k f = 0 := by
  constructor
  · rintro ⟨h,rfl⟩ f hf
    rw [← j.point,hf,map_zero]
  intro hk
  have hker : RingHom.ker j.pull.toRingHom ≤ RingHom.ker (B.point k).toRingHom :=
    fun f hf ↦ hk f hf
  let p := AlgHom.liftOfSurjective j.pull j.closed (B.point k) hker
  have hp (f) : p (j.pull f) = B.point k f := AlgHom.liftOfSurjective_apply ..
  refine ⟨A.point.symm p,B.point.injective (AlgHom.ext fun f ↦ ?_)⟩
  rw [← j.point,A.point.apply_symm_apply,hp]

end Langlands.HarishChandra

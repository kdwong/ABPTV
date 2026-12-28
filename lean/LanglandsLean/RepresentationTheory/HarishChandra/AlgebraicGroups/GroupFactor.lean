import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.GroupEmbedding
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Factorization through a closed subgroup -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

variable {H K L : Type*} [Group H] [Group K] [Group L]
  {A : ComplexAffineGroup H} {B : ComplexAffineGroup K} {C : ComplexAffineGroup L}

/-- The inclusion of vanishing ideals gives both the embedding and its differential.

Blueprint: harish_chandra.group_factor
-/
theorem GroupEmbedding.factor (j : GroupEmbedding A B) (e : GroupEmbedding C B)
    (hk : ∀ f, j.pull f = 0 → e.pull f = 0) :
    ∃ n : GroupEmbedding C A, e.i = j.i.comp n.i ∧
      (∀ f, n.pull (j.pull f) = e.pull f) ∧ ∀ X, j.di (n.di X) = e.di X := by
  have hker : RingHom.ker j.pull.toRingHom ≤ RingHom.ker e.pull.toRingHom := fun f hf ↦ hk f hf
  let p := AlgHom.liftOfSurjective j.pull j.closed e.pull hker
  have hp (f) : p (j.pull f) = e.pull f := AlgHom.liftOfSurjective_apply ..
  let u (x : L) := A.point.symm ((C.point x).comp p)
  have hu (x f) : A.point (u x) f = C.point x (p f) := by
    rw [show A.point (u x) = _ from A.point.apply_symm_apply ((C.point x).comp p)]
    rfl
  have he (x) : j.i (u x) = e.i x := by
    apply B.point.injective
    refine AlgHom.ext fun f ↦ ?_
    rw [← j.point,hu,hp,e.point]
  let v : L →* H :=
    { toFun := u
      map_one' := j.injective (by rw [he,map_one e.i,map_one j.i])
      map_mul' := fun x y ↦ j.injective (by rw [he,map_mul e.i,map_mul j.i,he,he]) }
  have hs : Function.Surjective p := by
    intro a
    obtain ⟨f,rfl⟩ := e.closed a
    exact ⟨j.pull f,hp f⟩
  let n : GroupEmbedding C A := ⟨v,p,fun x f ↦ (hu x f).symm,hs⟩
  refine ⟨n,MonoidHom.ext fun x ↦ (he x).symm,hp,fun X ↦ Orbit.tangent_ext fun f ↦ ?_⟩
  rw [← j.tangent,← n.tangent,← e.tangent]
  exact congrArg (C.tangent X) (hp f)

end Langlands.HarishChandra

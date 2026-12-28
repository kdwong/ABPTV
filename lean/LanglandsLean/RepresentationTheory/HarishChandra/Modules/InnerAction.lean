import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairConjugation
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.RestrictionJoint

/-! # The intertwiner for an inner automorphism of a pair -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra.GK

open Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} (X : GK P) (k : K)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The compact action gives the equivalence with the pullback by conjugation.

Blueprint: harish_chandra.inner_action
-/
theorem inner_equiv :
    ∃ a : Representation.Equiv X.obj.ρ (X.obj.ρ.comp
      (Parabolic.inclusion (PairEmbedding.inner P k).i (PairEmbedding.inner P k).b)),
      ∀ v, a v = X.compact k v := by
  let c := PairEmbedding.inner P k
  let a : X.obj ≃ₗ[ℂ] X.obj :=
    { (X.compact k) with
      invFun := X.compact k⁻¹
      left_inv := fun v ↦ by
        change X.compact k⁻¹ (X.compact k v) = v
        rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]
      right_inv := fun v ↦ by
        change X.compact k (X.compact k⁻¹ v) = v
        rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply] }
  let h : Hom X.compact X.differential (X.compact.comp c.i)
      (X.differential.comp c.b) := mkHom a.toLinearMap (fun x v ↦ by
        change X.compact k (X.compact x v) = X.compact (k*x*k⁻¹) (X.compact k v)
        rw [← End.mul_apply,← End.mul_apply,← map_mul,← map_mul,inv_mul_cancel_right])
      (X.compatible.2.1 k)
  refine ⟨Representation.Equiv.mk a (fun w ↦ ?_),fun v ↦ rfl⟩
  have he := h.isIntertwining' w
  change a.toLinearMap.comp (joint X.compact X.differential w) =
    (joint (X.compact.comp c.i) (X.differential.comp c.b) w).comp a.toLinearMap at he
  rw [c.restrict_joint,X.joint_eq] at he
  exact he

end Langlands.HarishChandra.GK

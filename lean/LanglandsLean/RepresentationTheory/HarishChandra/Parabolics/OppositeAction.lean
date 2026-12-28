import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetCharacter
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RadicalAdjoint

/-! # The half trace of the opposite action -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {B : Splitting e p'}
  {ν : ℂ → LieCharacter ℂ l} {η : Dual ℂ g}

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {a : l}

/-- The trace on the opposite nilradical changes the normalized twist.

Blueprint: harish_chandra.opposite_action
-/
theorem Opposite.action_shift [HasCentralRadical ℂ g] [HasCentralRadical ℂ l]
    (ho : Opposite A B a) (μ : LieCharacter ℂ l) (d : l →ₗ⁅ℂ⁆ End ℂ E) (Y : l) (v : E) :
    action A.r μ d (A.t Y) v + LinearMap.trace ℂ B.r.ker
        (LieModule.toEnd ℂ p' B.r.ker (B.t Y)) • v = action B.r μ d (B.t Y) v := by
  let t := LinearMap.trace ℂ B.r.ker (LieModule.toEnd ℂ p' B.r.ker (B.t Y))
  have he : halfTrace A.r (A.t Y) + t = halfTrace B.r (B.t Y) := by
    rw [ho.trace_eq]
    change -((1/2 : ℂ)*t) + t = (1/2 : ℂ)*t
    ring
  simp only [action,LieHom.coe_mk,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
    A.rt,B.rt,add_assoc,← add_smul]
  rw [he]

/-- The radical acts trivially on the normalized inducing space.

Blueprint: harish_chandra.opposite_action
-/
theorem Opposite.radical_zero (ho : Opposite A B a) (μ : LieCharacter ℂ l)
    (d : l →ₗ⁅ℂ⁆ End ℂ E) (X : B.r.ker) (v : E) : action B.r μ d X.val v = 0 := by
  have he : halfTrace B.r X.val = 0 := by
    change (1/2 : ℂ) * LinearMap.trace ℂ B.r.ker (ad ℂ B.r.ker X) = 0
    rw [ho.radical_trace,mul_zero]
  simp only [action,LieHom.coe_mk,LieHom.mem_ker.mp X.property,map_zero,LinearMap.zero_apply,he,add_zero,zero_smul]

/-- The linear contribution on the inducing module for either parabolic.

Blueprint: harish_chandra.opposite_action
-/
theorem IsRegularDirection.action_difference (hη : IsRegularDirection A B ν η)
    (d : l →ₗ⁅ℂ⁆ End ℂ E) :
    (∀ X v, (action A.r (ν 1) d X - action A.r (ν 0) d X) v = η (A.j X) • v) ∧
    ∀ X v, (action B.r (ν 1) d X - action B.r (ν 0) d X) v = η (B.j X) • v := by
  constructor
  · intro X v
    simp only [action,LieHom.coe_mk,LinearMap.smul_apply,LinearMap.id_apply,add_sub_add_left_eq_sub,← sub_smul,add_sub_add_right_eq_sub,hη.source]
  · intro X v
    simp only [action,LieHom.coe_mk,LinearMap.smul_apply,LinearMap.id_apply,add_sub_add_left_eq_sub,← sub_smul,add_sub_add_right_eq_sub,hη.target]

end Langlands.HarishChandra.Parabolic

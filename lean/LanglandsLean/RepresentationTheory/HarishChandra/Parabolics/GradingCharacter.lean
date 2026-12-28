import LanglandsLean.RepresentationTheory.HarishChandra.Families.GradingLine

/-! # Varying an arbitrary character in the direction of the grading -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {B : Splitting e p'}
  {a : l} (ho : Opposite A B a)

include ho

set_option backward.isDefEq.respectTransparency false in
/-- An arbitrary allowed character belongs to the affine line of
characters with direction defined by the Killing form.

Blueprint: harish_chandra.grading_character
-/
theorem Opposite.exists_grading_line (ν : LieCharacter ℂ l)
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (hk : ∀ Z, killingForm ℂ g (e.b a) (P.embedding Z) = 0)
    (hs : ∀ k, (∀ X, killingForm ℂ g (e.b a) (P.adjoint k X) =
      killingForm ℂ g (e.b a) X) → ∃ h, k = e.i h)
    (hθ : ∃ s : Submodule ℂ g, (∀ X, ∃ Z Y, Y ∈ s ∧ X = P.embedding Z + Y) ∧
      ∀ Y ∈ s, ∀ X ∈ s, ∃ Z, ⁅Y,X⁆ = P.embedding Z) :
    ∃ μ : ℂ → LieCharacter ℂ l, μ 0 = ν ∧ IsGradingLine e a μ ∧
      (∀ z h Z, μ z (Q.adjoint h Z) = μ z Z) ∧ (∀ z U, μ z (Q.embedding U) = 0) := by
  let D := (killingForm ℂ g (e.b a)).comp e.b.toLinearMap
  have hd (X Y : l) : D ⁅X,Y⁆ = 0 := by
    change killingForm ℂ g (e.b a) (e.b ⁅X,Y⁆) = 0
    rw [e.b.map_lie,killingForm,← LieModule.traceForm_apply_lie_apply,← e.b.map_lie,
      ho.central,map_zero,map_zero,LinearMap.zero_apply]
  let μ (z : ℂ) : LieCharacter ℂ l :=
    ⟨ν.toLinearMap + z • D, fun {X Y} ↦ by
      change ν ⁅X,Y⁆ + z * D ⁅X,Y⁆ = ⁅ν X + z * D X,ν Y + z * D Y⁆
      rw [lieCharacter_apply_lie,hd,mul_zero,add_zero,Ring.lie_def,mul_comm,sub_self]⟩
  have hμ (z : ℂ) (X : l) : μ z X = ν X + z * D X := rfl
  refine ⟨μ,?_,⟨?_,?_,hk,hs,hθ⟩,?_,?_⟩
  · ext Y
    rw [hμ,zero_mul,add_zero]
  · intro Y
    refine ⟨D Y • LinearMap.id,fun z ↦ ?_⟩
    change μ z Y - μ 0 Y = D Y * z
    rw [hμ,hμ,zero_mul,add_zero,add_sub_cancel_left,mul_comm]
  · intro Y
    rw [hμ,hμ,one_mul,zero_mul,add_zero,add_sub_cancel_left]
    rfl
  · intro z h Y
    have := P.finite
    let u (k : K) : g ≃ₗ⁅ℂ⁆ g :=
      { toLinearMap := P.adjoint k
        invFun := P.adjoint k⁻¹
        left_inv := fun v ↦ by
          change P.adjoint k⁻¹ (P.adjoint k v) = v
          rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]
        right_inv := fun v ↦ by
          change P.adjoint k (P.adjoint k⁻¹ v) = v
          rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
        map_lie' := P.map_lie k _ _ }
    have he := killingForm_of_equiv_apply (u (e.i h)) (e.b a) (e.b Y)
    change killingForm ℂ g (P.adjoint (e.i h) (e.b a)) (P.adjoint (e.i h) (e.b Y)) =
      killingForm ℂ g (e.b a) (e.b Y) at he
    rw [e.equivariant,e.equivariant,ho.fixed] at he
    rw [hμ,hμ,hν,show D (Q.adjoint h Y) = D Y from he]
  · intro z U
    rw [hμ,hν₀,show D (Q.embedding U) = 0 by
      change killingForm ℂ g (e.b a) (e.b (Q.embedding U)) = 0
      rw [← e.compatible,hk],mul_zero,add_zero]

end Langlands.HarishChandra.Parabolic

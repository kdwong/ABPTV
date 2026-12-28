import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicSplitting
import Mathlib.Tactic.Group

/-! # The action of a grading reversal on the compact Levi -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a : l}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The inverse of a grading reversal is another grading reversal.

Blueprint: harish_chandra.reversing_compact_levi
-/
theorem reverses_inverse {k : K} {Y : g} (hk : P.adjoint k Y = -Y) :
    P.adjoint k⁻¹ Y = -Y := by
  have he := congrArg (P.adjoint k⁻¹) hk
  rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply,map_neg] at he
  exact neg_eq_iff_eq_neg.mp he.symm

/-- Conjugation by a grading reversal preserves the full compact Levi.

Blueprint: harish_chandra.reversing_compact_levi
-/
theorem Opposite.reversing_compact_levi (ho : Opposite A B a)
    (hs : ∀ x, P.adjoint x (e.b a) = e.b a → ∃ h, x = e.i h)
    {k : K} (hk : P.adjoint k (e.b a) = -e.b a) :
    ∃ b : H ≃* H, ∀ h, k * e.i h * k⁻¹ = e.i (b h) := by
  have hn (x : K) (hx : P.adjoint x (e.b a) = -e.b a) (h : H) :
      ∃ y, x * e.i h * x⁻¹ = e.i y := by
    apply hs
    rw [map_mul,map_mul,End.mul_apply,End.mul_apply,reverses_inverse hx,
      map_neg,e.equivariant,ho.fixed,map_neg,hx,neg_neg]
  choose f hf using hn k hk
  choose t ht using hn k⁻¹ (reverses_inverse hk)
  have hl (h) : t (f h) = h := by
    apply e.injective
    rw [← ht,← hf,inv_inv,← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right]
  have hr (h) : f (t h) = h := by
    apply e.injective
    rw [← hf,← ht,inv_inv,← mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right]
  let b : H ≃* H :=
    { toFun := f
      invFun := t
      left_inv := hl
      right_inv := hr
      map_mul' := fun x y ↦ by
        apply e.injective
        rw [← hf,map_mul,map_mul,← hf,← hf]
        group }
  exact ⟨b,hf⟩

end Langlands.HarishChandra.Parabolic

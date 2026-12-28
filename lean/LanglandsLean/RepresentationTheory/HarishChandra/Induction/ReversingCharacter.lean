import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairConjugation
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicSplitting
import Mathlib.Algebra.Lie.Character

/-! # Pullback of inducing characters by a compact representative -/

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

/-- The two compact restrictions on an inducing character are preserved
when conjugation preserves the compact Levi and Levi algebra.

Blueprint: harish_chandra.reversing_character
-/
theorem Splitting.conjugate_character (A : Splitting e p)
    (k : K) (b : H ≃* H) (f : l →ₗ⁅ℂ⁆ l)
    (hb : ∀ h, k * e.i h * k⁻¹ = e.i (b h))
    (hf : ∀ X, P.adjoint k (e.b X) = e.b (f X))
    (ν : LieCharacter ℂ l) (hν : ∀ h X, ν (Q.adjoint h X) = ν X)
    (hν₀ : ∀ Z, ν (Q.embedding Z) = 0) :
    (∀ h X, ν (f (Q.adjoint h X)) = ν (f X)) ∧ ∀ Z, ν (f (Q.embedding Z)) = 0 := by
  constructor
  · intro h X
    have he : f (Q.adjoint h X) = Q.adjoint (b h) (f X) := by
      apply e.faithful
      rw [← hf,← e.equivariant,← e.equivariant,← hf,← hb,
        ← End.mul_apply,← End.mul_apply,← map_mul,← map_mul,inv_mul_cancel_right]
    rw [he,hν]
  intro Z
  have he : A.j (A.t (f (Q.embedding Z))) =
      P.embedding ((PairEmbedding.inner P k).di (e.di Z)) := by
    rw [A.jt,← hf,(PairEmbedding.inner P k).compatible,e.compatible]
    rfl
  obtain ⟨W,hW,_⟩ := A.intersection _ _ he
  have h := congrArg A.r hW
  rw [A.rt,A.rt] at h
  rw [← h,hν₀]

end Langlands.HarishChandra.Parabolic

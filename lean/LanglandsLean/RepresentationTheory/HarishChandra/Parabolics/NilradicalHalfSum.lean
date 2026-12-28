import LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedInduction

/-! # The trace weight of a Levi nilradical -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Parabolic

variable {X l : Type*} [AddCommGroup X] [Module ℝ X] [LieRing l] [LieAlgebra ℂ l]

/-- The adjoint half trace on the span of the nilradical generators, in real
split coordinates.

Blueprint: harish_chandra.nilradical_half_sum
-/
def IsNilradicalHalfSum (N : Set l) (Z : Dual ℝ X → l) (ρ : X) : Prop :=
  ∀ y, ∃ A : End ℂ (Submodule.span ℂ N), (∀ v, (A v).val = ⁅Z y,v.val⁆) ∧
    (1 / 2 : ℂ) * LinearMap.trace ℂ (Submodule.span ℂ N) A = (y ρ : ℂ)

end Langlands.HarishChandra.Parabolic

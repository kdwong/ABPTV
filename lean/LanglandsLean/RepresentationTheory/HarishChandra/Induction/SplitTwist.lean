import LanglandsLean.RepresentationTheory.HarishChandra.Families.SplitFamily

/-! # The split twist has the required affine and compact characters -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K C g m Ω : Type*} [Group K] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
  [AddCommGroup Ω] [Module ℂ Ω]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m}
  {e : PairEmbedding M P} {A : Ω →ₗ[ℂ] m}

variable (h : IsSplitFamily e A) (ν : LieCharacter ℂ m)

/-- The variation at a given Levi element.

Blueprint: harish_chandra.split_family_twist
-/
theorem gradingTwist_apply (z : Ω) (X : m) :
    gradingTwist h ν z X = ν X + killingForm ℂ g (e.b (A z)) (e.b X) := rfl

/-- The twist at zero is the original character.

Blueprint: harish_chandra.split_family_twist
-/
theorem gradingTwist_zero : gradingTwist h ν 0 = ν := by
  ext X
  rw [gradingTwist_apply,map_zero,map_zero,map_zero,LinearMap.zero_apply,add_zero]

/-- Every coordinate of the family is affine.

Blueprint: harish_chandra.split_family_twist
-/
theorem gradingTwist_affine (Y : m) :
    ∃ f : Dual ℂ Ω, ∀ z, gradingTwist h ν z Y - gradingTwist h ν 0 Y = f z := by
  refine ⟨(killingForm ℂ g (e.b Y)).comp (e.b.toLinearMap.comp A),fun z ↦ ?_⟩
  rw [gradingTwist_zero,gradingTwist_apply,add_sub_cancel_left]
  exact LieModule.traceForm_comm ℂ g g _ _

/-- Invariance under the full compact Levi.

Blueprint: harish_chandra.split_family_twist
-/
theorem gradingTwist_fixed (hν : ∀ k X, ν (M.adjoint k X) = ν X)
    (z : Ω) (k : C) (X : m) : gradingTwist h ν z (M.adjoint k X) = gradingTwist h ν z X := by
  rw [gradingTwist_apply,gradingTwist_apply,hν,← e.equivariant,Osborne.killing_transport,
    ← map_inv,e.equivariant,h.fixed]

/-- The infinitesimal compact character is unchanged.

Blueprint: harish_chandra.split_family_twist
-/
theorem gradingTwist_compact (hν : ∀ U, ν (M.embedding U) = 0)
    (z : Ω) (U : M.group.Lie) : gradingTwist h ν z (M.embedding U) = 0 := by
  rw [gradingTwist_apply,hν,← e.compatible,h.compact,add_zero]

end Langlands.HarishChandra.Parabolic

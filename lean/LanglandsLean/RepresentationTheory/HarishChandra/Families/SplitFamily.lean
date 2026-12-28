import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradingCharacter
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneKilling

/-! # Variation of a character in several split directions -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K C g m Ω : Type*} [Group K] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
  [AddCommGroup Ω] [Module ℂ Ω]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m}
  {e : PairEmbedding M P} {A : Ω →ₗ[ℂ] m}

/-- A central family fixed by the compact Levi and orthogonal to the compact algebra.

Blueprint: harish_chandra.split_family
-/
structure IsSplitFamily (e : PairEmbedding M P) (A : Ω →ₗ[ℂ] m) : Prop where
  central : ∀ z (Y : m), ⁅A z,Y⁆ = 0
  fixed : ∀ z h, M.adjoint h (A z) = A z
  compact : ∀ z Z, killingForm ℂ g (e.b (A z)) (P.embedding Z) = 0

/-- Add the Killing functional of the given split element to the base character.

Blueprint: harish_chandra.split_family
-/
def gradingTwist (h : IsSplitFamily e A) (ν : LieCharacter ℂ m) (z : Ω) : LieCharacter ℂ m :=
  ⟨ν.toLinearMap + (killingForm ℂ g (e.b (A z))).comp e.b.toLinearMap,fun {X Y} ↦ by
    have hb : killingForm ℂ g (e.b (A z)) (e.b ⁅X,Y⁆) = 0 := by
      rw [e.b.map_lie,killingForm,← LieModule.traceForm_apply_lie_apply,
        ← e.b.map_lie,h.central,map_zero,map_zero,LinearMap.zero_apply]
    change ν ⁅X,Y⁆ + killingForm ℂ g (e.b (A z)) (e.b ⁅X,Y⁆) = ⁅_,_⁆
    rw [lieCharacter_apply_lie,hb,add_zero,Ring.lie_def,mul_comm,sub_self]⟩

end Langlands.HarishChandra.Parabolic

import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallDirection
import LanglandsLean.RepresentationTheory.HarishChandra.Families.RescaleGrading
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradingStabilizer

/-! # The inner one-parameter family at a relative wall -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K C g m Ω : Type*} [Group K] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
  [AddCommGroup Ω] [Module ℂ Ω]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m}
  {e : PairEmbedding M P} {A : Ω →ₗ[ℂ] m}

variable {H l : Type*} [Group H] [LieRing l] [LieAlgebra ℂ l]
  {Q : HarishChandraPair H l} {e₀ : PairEmbedding M P}
  {j : PairEmbedding Q P} {n : PairEmbedding M Q} {α : Dual ℂ Ω}

variable {p q : Type*} [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  {B : Splitting n p} {B' : Splitting n q}
  (W : WallDirection j n A α) (ho : Opposite B B' W.b)

include ho

set_option quotPrecheck false
local notation "r₀" => ((W.p / W.q : ℝ) : ℂ)

set_option maxHeartbeats 1100000 in
/-- The wall parameter has the same centralizer after positive rescaling.

Blueprint: harish_chandra.inner_wall_character
-/
theorem WallDirection.inner_character [HasCentralRadical ℂ l]
    (ν : LieCharacter ℂ m) (hν : ∀ h X, ν (M.adjoint h X) = ν X)
    (hν₀ : ∀ U, ν (M.embedding U) = 0)
    (hs : ∀ k, Q.adjoint k (n.b W.b) = n.b W.b → ∃ h, k = n.i h)
    (hθ : ∃ s : Submodule ℂ l, (∀ X, ∃ Z Y, Y ∈ s ∧ X = Q.embedding Z + Y) ∧
      ∀ Y ∈ s, ∀ X ∈ s, ∃ Z, ⁅Y,X⁆ = Q.embedding Z) :
    ∃ μ : ℂ → LieCharacter ℂ m, μ 0 = ν ∧ IsGradingLine n (r₀ • W.b) μ ∧
      (∀ z h X, μ z (M.adjoint h X) = μ z X) ∧ (∀ z U, μ z (M.embedding U) = 0) := by
  have hr := div_pos W.pos W.pos'
  have hn : r₀ ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  refine (ho.smul hr).exists_grading_line ν hν hν₀ ?_ ?_ hθ
  · intro U
    rw [map_smul,map_smul,LinearMap.smul_apply,W.compact,smul_zero]
  intro k he
  apply hs
  apply (Osborne.killing_stabilizer Q k _ W.derived).mp
  intro X
  have h := he X
  rw [map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at h
  exact mul_left_cancel₀ hn h

end Langlands.HarishChandra.Parabolic

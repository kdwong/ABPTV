import LanglandsLean.RepresentationTheory.HarishChandra.Families.SplitFamily
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RadicalBrackets

/-! # The transverse direction of a wall Levi -/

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

/-- A real relative rank-one direction and its two Killing squares.

Blueprint: harish_chandra.wall_direction
-/
structure WallDirection (j : PairEmbedding Q P) (n : PairEmbedding M Q)
    (A : Ω →ₗ[ℂ] m) (α : Dual ℂ Ω) where
  b : m
  derived : n.b b ∈ derivedSeries ℂ l 1
  transverse : ∀ z (Y : l), ⁅n.b (A z) - α z • n.b b,Y⁆ = 0
  rank : ∀ X, n.b X ∈ derivedSeries ℂ l 1 → ∃ Y ∈ derivedSeries ℂ m 1,
    ∃ (Z : M.group.Lie) (c : ℂ), X = Y + M.embedding Z + c • b
  compact : ∀ U, killingForm ℂ l (n.b b) (Q.embedding U) = 0
  p : ℝ
  q : ℝ
  ambient : killingForm ℂ g (j.b (n.b b)) (j.b (n.b b)) = (p : ℂ)
  inner : killingForm ℂ l (n.b b) (n.b b) = (q : ℂ)
  pos : 0 < p
  pos' : 0 < q

end Langlands.HarishChandra.Parabolic

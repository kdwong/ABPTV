import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ParabolicStage
import LanglandsLean.RepresentationTheory.HarishChandra.Families.InducedWallFamily
import LanglandsLean.RepresentationTheory.HarishChandra.Families.ParallelLines
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteGenerationEquiv

/-! # A pair of inverse images in a wall Levi -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

variable {Ω K C g p q m E : Type*} [Group K] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] [LieRing m] [LieAlgebra ℂ m]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup Ω] [Module ℂ Ω]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m} {e₀ : PairEmbedding M P}
  {U : Splitting e₀ p} {U' : Splitting e₀ q} {ν : Ω → LieCharacter ℂ m}
  {τ : Representation ℂ C E} {d : m →ₗ⁅ℂ⁆ Module.End ℂ E}

universe u

/-- Factorization of the two parabolics and characters through the
same larger Levi, independently of the inducing module.

Blueprint: harish_chandra.wall_stage
-/
structure WallStage (U : Splitting e₀ p) (U' : Splitting e₀ q)
    (ν : Ω → LieCharacter ℂ m) (L : Module.Dual ℂ Ω) where
  H : Type u
  [grp : Group H]
  l : Type u
  [ring : LieRing l]
  [alg : LieAlgebra ℂ l]
  [red : HasCentralRadical ℂ l]
  Q : HarishChandraPair H l
  [compactRed : HasCentralRadical ℂ Q.group.Lie]
  e : PairEmbedding Q P
  n : PairEmbedding M Q
  a : Type u
  [ar : LieRing a]
  [aa : LieAlgebra ℂ a]
  A : Splitting e a
  b : Type u
  [br : LieRing b]
  [ba : LieAlgebra ℂ b]
  B : Splitting n b
  b' : Type u
  [br' : LieRing b']
  [ba' : LieAlgebra ℂ b']
  B' : Splitting n b'
  c : m
  opposite : Opposite B B' c
  η : Ω → LieCharacter ℂ l
  μ : ℂ → LieCharacter ℂ m
  grading : IsGradingLine n c μ
  outer : ∀ z h Y, η z (Q.adjoint h Y) = η z Y
  outer_zero : ∀ z Y, η z (Q.embedding Y) = 0
  inner : ∀ t h Y, μ t (M.adjoint h Y) = μ t Y
  inner_zero : ∀ t Y, μ t (M.embedding Y) = 0
  source : IsParabolicStage U A B ν η (μ ∘ L)
  target : IsParabolicStage U' A B' ν η (μ ∘ L)

end Langlands.HarishChandra.Parabolic

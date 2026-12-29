import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallDirection
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.InverseParabolic

/-! # The geometry of a relative wall -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

variable {Ω K C g p q m : Type*} [Group K] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] [LieRing m] [LieAlgebra ℂ m]
  [AddCommGroup Ω] [Module ℂ Ω]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m} {e₀ : PairEmbedding M P}
  {U : Splitting e₀ p} {U' : Splitting e₀ q} {D : Ω →ₗ[ℂ] m} {α : Module.Dual ℂ Ω}

universe u

/-- The common larger Levi and the two inverse images, without inducing characters.

Blueprint: harish_chandra.wall_levi
-/
structure WallLevi (U : Splitting e₀ p) (U' : Splitting e₀ q)
    (D : Ω →ₗ[ℂ] m) (α : Module.Dual ℂ Ω) where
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
  inclusion : ∀ X, e₀.b X = e.b (n.b X)
  source : IsInverseParabolic U A B
  target : IsInverseParabolic U' A B'
  W : WallDirection e n D α
  opposite : Opposite B B' W.b
  stabilizer : ∀ k, Q.adjoint k (n.b W.b) = n.b W.b → ∃ h, k = n.i h
  fixed : ∀ k z, Q.adjoint k (n.b (D z) - α z • n.b W.b) = n.b (D z) - α z • n.b W.b
  cartan : ∃ s : Submodule ℂ l, (∀ X, ∃ Z Y, Y ∈ s ∧ X = Q.embedding Z + Y) ∧
    ∀ Y ∈ s, ∀ X ∈ s, ∃ Z, ⁅Y,X⁆ = Q.embedding Z

end Langlands.HarishChandra.Parabolic

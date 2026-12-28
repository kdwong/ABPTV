import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairEmbedding
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallDirection

/-! # The centralizer of the split directions tangent to a relative wall -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

universe w

variable {V K C g m : Type*} [Group K] [Group C] [AddCommGroup V] [Module ℝ V]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m}
  {e₀ : PairEmbedding M P} {J : V →ₗ[ℝ] m} {f : Dual ℝ V}

/-- A closed reductive Levi pair at an unoriented wall of the relative parameter space.

Blueprint: harish_chandra.relative_levi
-/
structure RelativeLevi (e₀ : PairEmbedding M P) (J : V →ₗ[ℝ] m) (f : Dual ℝ V) where
  H : Type w
  [grp : Group H]
  l : Type w
  [ring : LieRing l]
  [alg : LieAlgebra ℂ l]
  [red : HasCentralRadical ℂ l]
  Q : HarishChandraPair H l
  [compactRed : HasCentralRadical ℂ Q.group.Lie]
  j : PairEmbedding Q P
  n : PairEmbedding M Q
  group : e₀.i = j.i.comp n.i
  inclusion : ∀ X, e₀.b X = j.b (n.b X)
  centralizer : ∀ X : g, (∀ v, f v = 0 → ⁅e₀.b (J v),X⁆ = 0) ↔ ∃ Y, j.b Y = X
  compact : ∀ X U, j.b X = P.embedding U → ∃ Z, j.di Z = U
  fixed : ∀ k v, f v = 0 → Q.adjoint k (n.b (J v)) = n.b (J v)

attribute [instance] RelativeLevi.grp RelativeLevi.ring RelativeLevi.alg RelativeLevi.red
  RelativeLevi.compactRed

end Langlands.HarishChandra.Parabolic

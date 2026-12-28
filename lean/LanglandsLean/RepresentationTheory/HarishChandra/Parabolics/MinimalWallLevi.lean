import LanglandsLean.RepresentationTheory.HarishChandra.Induction.SplitLevi
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallLevi

/-! # The geometry of a minimal relative wall -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g u I : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]

universe v

attribute [local instance] WallLevi.grp WallLevi.ring WallLevi.alg

/-- Two conjugate minimal parabolics in a larger Levi, with no inducing characters.

Blueprint: harish_chandra.minimal_wall_levi
-/
structure MinimalWallLevi (P : HarishChandraPair K g) (i : u →ₗ⁅ℂ⁆ g)
    (Z : I → g) (r : I → ℂ) (s : I → I) where
  C : Type v
  [grp : Group C]
  m : Type v
  [ring : LieRing m]
  [alg : LieAlgebra ℂ m]
  [red : HasCentralRadical ℂ m]
  M : HarishChandraPair C m
  [compactRed : HasCentralRadical ℂ M.group.Lie]
  e : PairEmbedding M P
  Y : I → m
  split : IsSplitLevi M Y
  inclusion : ∀ y, e.b (Y y) = Z y
  p : Type v
  [pr : LieRing p]
  [pa : LieAlgebra ℂ p]
  A : Splitting e p
  q : Type v
  [qr : LieRing q]
  [qa : LieAlgebra ℂ q]
  B : Splitting e q
  k : K
  representative : ∀ y, P.adjoint k (Z y) = Z (s y)
  radical : ∀ X, A.r X = 0 → ∃ U, i U = A.j X
  onto : ∀ U, ∃ X, A.j X = i U ∧ A.r X = 0
  isomorphism : p ≃ₗ⁅ℂ⁆ q
  transport : ∀ X, B.j (isomorphism X) = P.adjoint k (A.j X)
  kernel : ∀ X, B.r (isomorphism X) = 0 ↔ A.r X = 0
  grading : ∃ y, ∀ X, A.r X = 0 → ∃ T, ⁅A.t (Y y),T⁆ = X
  compact : ∀ y U, killingForm ℂ g (Z y) (P.embedding U) = 0
  source : ∀ y, halfTrace A.r (A.t (Y y)) = r y
  α : Module.Dual ℂ (Submodule.span ℂ (Set.range Y))
  wall : WallLevi.{v} A B (Submodule.span ℂ (Set.range Y)).subtype α
  member : k ∈ Set.range wall.e.i

end Langlands.HarishChandra.Parabolic

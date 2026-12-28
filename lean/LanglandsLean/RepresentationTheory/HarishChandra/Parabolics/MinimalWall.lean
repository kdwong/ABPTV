import LanglandsLean.RepresentationTheory.HarishChandra.Induction.SplitLevi
import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericWall

/-! # Geometry of a change of minimal parabolic -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g u I : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]

universe v

/-- An adjacent pair of minimal parabolics, a compact representative
and the restriction of inducing characters to transverse lines.

Blueprint: harish_chandra.minimal_wall
-/
structure MinimalWall (P : HarishChandraPair K g) (i : u →ₗ⁅ℂ⁆ g)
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
  conjugate : ∀ U, ∃ X, B.j X = P.adjoint k (i U) ∧ B.r X = 0
  trace_source : ∀ X, A.r X = 0 → halfTrace A.r X = 0
  trace_target : ∀ X, B.r X = 0 → halfTrace B.r X = 0
  source : ∀ y, halfTrace A.r (A.t (Y y)) = r y
  target : ∀ y, halfTrace B.r (B.t (Y (s y))) = r y
  Ω : Type v
  [ag : AddCommGroup Ω]
  [mod : Module ℂ Ω]
  ν : Ω → LieCharacter ℂ m
  L : Module.Dual ℂ Ω
  stage : WallStage.{v} A B ν L
  invariant : ∀ z h X, ν z (M.adjoint h X) = ν z X
  trivial : ∀ z U, ν z (M.embedding U) = 0
  transverse : ∀ c b : Module.Dual ℂ g, (∃ y, b (Z (s y)) ≠ b (Z y)) →
    ∃ x w, L w ≠ 0 ∧ ∀ (z : ℂ) y, ν (x + z • w) (Y y) + r y = c (Z y) + z * b (Z y)

end Langlands.HarishChandra.Parabolic

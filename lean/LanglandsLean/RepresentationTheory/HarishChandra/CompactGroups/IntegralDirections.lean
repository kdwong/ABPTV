import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactForm

/-! # Integral compact directions -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Casimir

variable {K : Type*} [Group K]

/-- Integrality of real frequencies on the coordinate ring.

Blueprint: harish_chandra.integral_directions
-/
def IsIntegralDirection (G : ComplexAffineGroup K) (Y : G.Lie) : Prop :=
  ∀ (s : ℝ) (a : G.Coord), a ≠ 0 → Y.val a = ((s : ℂ) * Complex.I) • a → ∃ n : ℤ, s = (n : ℝ)

/-- A finite spanning set of integral directions in the compact real span.

Blueprint: harish_chandra.integral_directions
-/
def HasIntegralSpan {g ι : Type*} [LieRing g] [LieAlgebra ℂ g] [Fintype ι]
    (P : HarishChandraPair K g) (z : ι → P.group.Lie) : Prop :=
  ∃ S : Finset P.group.Lie, Submodule.span ℂ (S : Set P.group.Lie) = ⊤ ∧
    ∀ Y ∈ S, IsIntegralDirection P.group Y ∧ ∃ t : ι → ℝ, Y = ∑ i, (t i : ℂ) • z i

end Langlands.HarishChandra.Casimir

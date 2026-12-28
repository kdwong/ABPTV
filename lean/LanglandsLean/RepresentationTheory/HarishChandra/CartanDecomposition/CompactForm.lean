import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.CompactDifferential
import Mathlib.Analysis.InnerProductSpace.Defs

/-! # The compact form conditions and adapted directions -/

noncomputable section

open Langlands.RealCoveringGroups
open scoped Classical

namespace Langlands.HarishChandra.Casimir

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {K g ι : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype ι]

/-- The compact directions transform orthogonally under the full compact
group. Their infinitesimal actions on finite real duals are skew symmetric
for positive definite inner products.

Blueprint: harish_chandra.compact_form
-/
structure IsCompactForm (P : HarishChandraPair K g) (z : ι → P.group.Lie) : Prop where
  orthogonal : ∀ k : K, ∃ U : ι → ι → ℂ,
    (∀ j l, (∑ i, U i j * U i l) = if j = l then 1 else 0) ∧
    ∀ i, P.adjoint k (P.embedding (z i)) = ∑ j, U i j • P.embedding (z j)
  positive : ∀ (V : Type v) [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [Module.Finite ℂ V] {ρ : Representation ℂ K V} (h : P.group.IsRational ρ),
    ∃ B : InnerProductSpace.Core ℝ (Module.Dual ℝ V),
      ∀ i x y, B.inner x (((compactDifferential h (z i)).restrictScalars ℝ).dualMap y) =
        -B.inner (((compactDifferential h (z i)).restrictScalars ℝ).dualMap x) y

/-- The compact and noncompact bracket tables, with a distinguished
positive split direction.

Blueprint: harish_chandra.compact_form
-/
structure IsAdapted (P : HarishChandraPair K g) (z : ι → P.group.Lie)
    (X : ι → g) (d a : ι → ι → ι → ℝ) (h : ι) : Prop where
  compact : ∀ i j, ⁅P.embedding (z i), P.embedding (z j)⁆ =
    ∑ k, (d i j k : ℂ) • P.embedding (z k)
  mixed : ∀ i j, ⁅P.embedding (z i), X j⁆ = ∑ k, (a i j k : ℂ) • X k
  skew : ∀ i j k, a i j k = -a i k j
  diagonal : ∀ i k, i ≠ k → a i h k = 0
  grading : ∀ i, 1 ≤ 2 * a i h i ∨ (a i h i = 0 ∧ (z i = 0 ∨ X i = 0))

end Langlands.HarishChandra.Casimir

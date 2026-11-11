import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.RepresentationTheory.Basic

/-!
# Joint smoothness of a finite-dimensional representation

Smoothness of the orbit maps implies smoothness of the action on the
product with the representation space. The proof expands the variable
vector in a finite real basis.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

/-- Smooth orbit maps of a finite-dimensional representation give a
jointly smooth action.

Blueprint: unitary_shimura.smooth_compact_realization
-/
theorem contMDiff_finiteRepresentation_action
    {E H G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Monoid G] [TopologicalSpace G] [ChartedSpace H G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ G V)
    (hρ : ∀ v : V, ContMDiff I 𝓘(ℝ, V) ∞ (fun g ↦ ρ g v)) :
    ContMDiff (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ (fun p : G × V ↦ ρ p.1 p.2) := by
  let : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  let b := Module.finBasis ℝ V
  have hs : ContMDiff (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
      (fun p : G × V ↦ ∑ i, b.repr p.2 i • ρ p.1 (b i)) := by
    apply contMDiff_finsetSum
    intro i _
    have hc : ContMDiff (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) ∞
        (fun p : G × V ↦ b.repr p.2 i) :=
      (b.coord i).toContinuousLinearMap.contMDiff.comp contMDiff_snd
    exact hc.smul ((hρ (b i)).comp contMDiff_fst)
  have he (p : G × V) : (∑ i, b.repr p.2 i • ρ p.1 (b i)) = ρ p.1 p.2 := by
    let L := (ρ p.1).restrictScalars ℝ
    change (∑ i, b.repr p.2 i • L (b i)) = L p.2
    simp_rw [← map_smul, ← map_sum, b.sum_repr]
  exact (funext he) ▸ hs

end Langlands.RealCoveringGroups

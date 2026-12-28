import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactDirections
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactMeanInvariance
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Restriction to a compact real form of an algebraic group -/

noncomputable section

open MeasureTheory Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra.Jacquet

variable {K J : Type*} [Group K] [Fintype J]
  {G : ComplexAffineGroup K} {Z : J → G.Lie}

/-- Real compact directions, scalar coordinates and a normalized mean.

Blueprint: harish_chandra.compact_real_form
-/
structure CompactRealForm (G : ComplexAffineGroup K) (Z : J → G.Lie) where
  L : Type
  [grp : Group L]
  [top : TopologicalSpace L]
  [topGroup : IsTopologicalGroup L]
  [hausdorff : T2Space L]
  [compact : CompactSpace L]
  [meas : MeasurableSpace L]
  [borel : BorelSpace L]
  a : L →* K
  injective : Function.Injective a
  continuous : ∀ f : G.Coord, Continuous (fun k ↦ G.point (a k) f)
  dense : Function.Injective (compactRestriction a continuous)
  conjugate : ∀ f, ∃ g, compactRestriction a continuous g =
    star (compactRestriction a continuous f)
  μ : Measure L
  [probability : IsProbabilityMeasure μ]
  [positive : μ.IsOpenPosMeasure]
  [left : μ.IsMulLeftInvariant]
  [right : μ.IsMulRightInvariant]
  paths : CompactDirections (compactRestriction a continuous) 1 (fun j ↦ (Z j).val)

attribute [instance] CompactRealForm.grp CompactRealForm.top CompactRealForm.topGroup
  CompactRealForm.hausdorff CompactRealForm.compact CompactRealForm.meas CompactRealForm.borel
  CompactRealForm.probability CompactRealForm.positive CompactRealForm.left CompactRealForm.right

end Langlands.HarishChandra.Jacquet

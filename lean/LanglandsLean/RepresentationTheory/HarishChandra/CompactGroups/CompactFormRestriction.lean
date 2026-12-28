import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactRealForm
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RationalRestriction

/-! # The compact real form as a set of points -/

noncomputable section

open Langlands.RealCoveringGroups
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Jacquet

variable {K J : Type*} [Group K] [Fintype J] {G : ComplexAffineGroup K} {Z : J → G.Lie}

/-- The compact points are Zariski dense.

Blueprint: harish_chandra.compact_form_restriction
-/
theorem CompactRealForm.dense_points (M : CompactRealForm G Z) : G.Dense M.a :=
  fun _ _ h ↦ M.dense (ContinuousMap.ext h)

/-- Restriction to the compact points is stable under conjugation.

Blueprint: harish_chandra.compact_form_restriction
-/
theorem CompactRealForm.conjugate_points (M : CompactRealForm G Z) (f : G.Coord) :
    ∃ g : G.Coord, ∀ k, G.point (M.a k) g = conj (G.point (M.a k) f) := by
  obtain ⟨g,hg⟩ := M.conjugate f
  exact ⟨g,fun k ↦ DFunLike.congr_fun hg k⟩

end Langlands.HarishChandra.Jacquet

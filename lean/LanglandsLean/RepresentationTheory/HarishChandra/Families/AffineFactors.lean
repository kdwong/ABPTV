import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Basic

/-! # Annihilating factors varying affinely along the line -/

noncomputable section

open Polynomial

namespace Langlands.HarishChandra.Jacquet

/-- Repetition of indices retains algebraic multiplicities.

Blueprint: harish_chandra.affine_factors
-/
def affineFactors {ι : Type*} (a b : ι → ℂ) (L : List ι) (z : ℂ) : Polynomial ℂ :=
  (L.map fun i ↦ X - C (a i + z * b i)).prod

end Langlands.HarishChandra.Jacquet

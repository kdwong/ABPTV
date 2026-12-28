import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CasimirDifference
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Spectral subspaces of the compact Casimir -/

noncomputable section

open Module.End

namespace Langlands.HarishChandra.Casimir

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]

/-- The sum of the eigenspaces of the compact Casimir for real eigenvalues
at most $b$.

Blueprint: harish_chandra.casimir_sublevel
-/
def sublevel (Z : ι → Module.End ℂ V) (b : ℝ) : Submodule ℂ V :=
  ⨆ r : ℝ, ⨆ _ : r ≤ b, (laplacian Z).eigenspace (r : ℂ)

end Langlands.HarishChandra.Casimir

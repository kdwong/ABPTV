import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! # The negative sum of squares and the compact Casimir difference -/

noncomputable section

namespace Langlands.HarishChandra.Casimir

variable {ι W : Type*} [Fintype ι] [AddCommGroup W]

/-- The negative sum of squares of the given compact generators.

Blueprint: harish_chandra.casimir_difference
-/
def laplacian {R : Type*} [CommRing R] [Module R W] (Z : ι → Module.End R W) :
    Module.End R W := -(∑ i, Z i * Z i)

/-- On a list of vectors the first term is the mixed action and the
second is the Casimir acting on the index space, with scale factor $t$.

Blueprint: harish_chandra.casimir_difference
-/
def difference [Module ℝ W] (A : ι → ι → ι → ℝ) (R : ι → ι → ℝ)
    (D : ι → Module.End ℝ W) (t : ℝ) : Module.End ℝ (ι → W) where
  toFun F j := (∑ i, ∑ k, A i j k • D i (F k)) + t • ∑ k, R j k • F k
  map_add' F G := by
    ext j
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' r F := by
    ext j
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_add, Finset.smul_sum,
      smul_comm _ r]

end Langlands.HarishChandra.Casimir

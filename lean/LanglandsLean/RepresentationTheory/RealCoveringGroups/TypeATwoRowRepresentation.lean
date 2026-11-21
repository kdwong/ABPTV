import LanglandsLean.RepresentationTheory.RealCoveringGroups.TwoRowDeletionSelfDual
import Mathlib.RepresentationTheory.FDRep

/-! # The two-row Specht representation and its contragredient -/

noncomputable section

open Equiv

namespace Langlands.RealCoveringGroups

/-- The two-row Specht representation indexed by its second row length.
The empty second row gives the trivial representation. The positive
second row uses the deletion-kernel realization in the subset permutation
representation. -/
abbrev typeATwoRowFDRep (n : ℕ) : ℕ → FDRep ℂ (Perm (Fin (n + 1)))
  | 0 => FDRep.of (Representation.trivial ℂ (Perm (Fin (n + 1))) ℂ)
  | k + 1 => FDRep.of (twoRowDeletionKernel (ι := Fin (n + 1)) k).toRepresentation

/-- The two-row representations, including the empty second row, are
self-contragredient. -/
def typeATwoRowFDRep_selfDual (n k : ℕ) :
    Representation.Equiv (typeATwoRowFDRep n k).ρ (Representation.dual (typeATwoRowFDRep n k).ρ) := by
  cases k with
  | zero =>
    let e : ℂ ≃ₗ[ℂ] Module.Dual ℂ ℂ :=
      { toFun := fun x ↦ x • LinearMap.id
        invFun := fun f ↦ f 1
        left_inv := by intro x; simp
        right_inv := by intro f; apply LinearMap.ext_ring; simp
        map_add' := by intro x y; exact add_smul x y _
        map_smul' := by intro a x; exact mul_smul a x _ }
    refine Representation.Equiv.mk e fun g ↦ ?_
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rfl
  | succ k => exact twoRowDeletionKernelSelfDual (ι := Fin (n + 1)) k

end Langlands.RealCoveringGroups

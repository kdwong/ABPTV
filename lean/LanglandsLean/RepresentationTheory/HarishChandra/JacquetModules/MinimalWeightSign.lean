import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetRoots
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Parabolic degree of a minimal weight vector -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p : Type*} [LieRing p] [LieAlgebra ℂ p]

/-- A nonzero eigenvector in the span of the positive directions
and the Levi has real nonnegative degree.

Blueprint: harish_chandra.minimal_weight_sign
-/
theorem Splitting.minimal_weight_sign (A : Splitting e p) {a : l}
    (ha : ∀ X : l, ⁅a,X⁆ = 0) {N : Set l} {Y : g}
    (hY : Y ∈ Submodule.span ℂ (A.positiveDirections a ∪ e.b '' N))
    (hne : Y ≠ 0) {c : ℂ} (he : ⁅e.b a,Y⁆ = c • Y) :
    ∃ t : ℝ, 0 ≤ t ∧ c = (t : ℂ) := by
  let D := ad ℂ g (e.b a)
  by_contra h
  have hle : Submodule.span ℂ (A.positiveDirections a ∪ e.b '' N) ≤
      ⨆ z : ℂ, ⨆ (_ : z ≠ c), D.eigenspace z := by
    refine Submodule.span_le.mpr ?_
    rintro Z (hz | ⟨W,_,rfl⟩)
    · obtain ⟨r,hr,he'⟩ := A.positive_eigen a _ hz
      exact Submodule.mem_iSup_of_mem (r : ℂ) (Submodule.mem_iSup_of_mem
        (show (r : ℂ) ≠ c from fun hh ↦ h ⟨r,hr.le,hh.symm⟩)
        (End.mem_eigenspace_iff.mpr he'))
    apply Submodule.mem_iSup_of_mem (0 : ℂ)
    apply Submodule.mem_iSup_of_mem (show (0 : ℂ) ≠ c from fun hh ↦ h ⟨0,le_rfl,
      by rw [← hh,Complex.ofReal_zero]⟩)
    rw [End.mem_eigenspace_iff,zero_smul]
    change ⁅e.b a,e.b W⁆ = 0
    rw [← e.b.map_lie,ha,map_zero]
  have hy : Y ∈ D.eigenspace c := End.mem_eigenspace_iff.mpr he
  exact hne (Submodule.disjoint_def.mp (D.eigenspaces_iSupIndep c) _ hy (hle hY))

end Langlands.HarishChandra.Parabolic

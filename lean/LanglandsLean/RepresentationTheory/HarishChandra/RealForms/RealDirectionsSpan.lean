import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Analysis.Complex.Basic

/-! # The real subspace of a complexification -/

noncomputable section

open scoped TensorProduct

namespace Langlands.HarishChandra

/-- The real infinitesimal directions span the complexified algebra.

Blueprint: harish_chandra.real_directions_span
-/
theorem real_directions_span (L : Type*) [AddCommGroup L] [Module ℝ L] :
    Submodule.span ℂ (Set.range fun X : L ↦ (1 : ℂ) ⊗ₜ[ℝ] X) = ⊤ := by
  refine top_unique fun t ht ↦ ?_
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add _ _ ha hb => exact Submodule.add_mem _ ha hb
  | tmul c X =>
    rw [TensorProduct.tmul_eq_smul_one_tmul]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨X,rfl⟩)

end Langlands.HarishChandra

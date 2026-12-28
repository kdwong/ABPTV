import TauCeti.LinearAlgebra.RootSystem.Positive
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.LongestElement
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Expansion of positive coroots and prescription of simple coroot values -/

noncomputable section

open scoped BigOperators
open RootPairing

namespace Langlands.RealCoveringGroups

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]
  (b : P.Base)

/-- The positive coroot expansion may be indexed by the simple roots
themselves, rather than by all roots with zero coefficients elsewhere. -/
theorem exists_positive_coroot_coefficients {i : ι} (hi : b.IsPos i) :
    ∃ c : b.support → ℕ, P.coroot i = ∑ j : b.support, c j • P.coroot j := by
  classical
  obtain ⟨c, _, hc⟩ := TauCeti.exists_coroot_eq_sum_nat_of_mem_posRoots P b hi
  rw [b.support.sum_subtype (p := (· ∈ b.support)) (by simp) (F := inferInstance)] at hc
  exact ⟨fun j ↦ c j, hc⟩

end Langlands.RealCoveringGroups

end

noncomputable section

open RootPairing Module

namespace Langlands.RealCoveringGroups

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] (b : P.Base)

/-- Every prescribed list of simple-coroot evaluations determines a unique
weight in the actual root space. -/
theorem exists_weight_with_simple_coroot_values (c : b.support → ℝ) :
    ∃ ξ : X, ∀ i : b.support, P.toLinearMap ξ (P.coroot i) = c i := by
  let f : Y →ₗ[ℝ] ℝ := b.toCoweightBasis.constr ℝ c
  refine ⟨P.toPerfPair.symm f, ?_⟩
  intro i
  change P.toPerfPair (P.toPerfPair.symm f) (P.coroot i) = c i
  rw [LinearEquiv.apply_symm_apply]
  simpa only [b.toCoweightBasis_apply] using b.toCoweightBasis.constr_basis ℝ c i

end Langlands.RealCoveringGroups

end

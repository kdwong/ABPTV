import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.Coordinates
import TauCeti.LinearAlgebra.RootSystem.Positive

/-! # Positive coroots outside the complementary Levi

The Levi simple roots are those whose parameter pairing is at most one.
For a positive coroot outside their real span, at least one violated simple
coroot occurs with a positive integral coefficient. No Dynkin type is fixed.
-/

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

/-- A positive coroot outside the span of the unviolated simple coroots
has a positive coefficient on a violated simple coroot. -/
theorem exists_violated_simple_coroot_coefficient
    (ν : Y →ₗ[ℝ] ℝ) {i : ι} (hi : b.IsPos i)
    (hout : P.coroot i ∉ Submodule.span ℝ
      (P.coroot '' {j | j ∈ b.support ∧ ν (P.coroot j) ≤ 1})) :
    ∃ c : b.support → ℕ,
      P.coroot i = ∑ j : b.support, c j • P.coroot j ∧
        ∃ j : b.support, 1 ≤ c j ∧ 1 < ν (P.coroot j) := by
  classical
  obtain ⟨c, hc⟩ := exists_positive_coroot_coefficients P b hi
  refine ⟨c, hc, ?_⟩
  by_contra hn
  apply hout
  rw [hc]
  apply Submodule.sum_mem
  intro j _
  by_cases hz : c j = 0
  · simp [hz]
  · rw [← Nat.cast_smul_eq_nsmul ℝ]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨j, ⟨j.property, ?_⟩, rfl⟩
    by_contra hle
    exact hn ⟨j, Nat.one_le_iff_ne_zero.mpr hz, lt_of_not_ge hle⟩

/-- The parameter pairing with every positive outside-Levi coroot exceeds
one. This is the root-system assertion needed for invertibility of all
outside factors in the FPP deformation. -/
theorem one_lt_positive_coroot_pairing_outside_levi
    (ν : Y →ₗ[ℝ] ℝ) (hdom : ∀ j : b.support, 0 ≤ ν (P.coroot j))
    {i : ι} (hi : b.IsPos i)
    (hout : P.coroot i ∉ Submodule.span ℝ
      (P.coroot '' {j | j ∈ b.support ∧ ν (P.coroot j) ≤ 1})) :
    1 < ν (P.coroot i) := by
  obtain ⟨c, hc, j, hj, hνj⟩ := exists_violated_simple_coroot_coefficient P b ν hi hout
  have he : ν (P.coroot i) = ∑ j : b.support, (c j : ℝ) * ν (P.coroot j) := by
    rw [hc, map_sum]
    simp only [map_nsmul, nsmul_eq_mul]
  rw [he]
  exact one_lt_sum_coroot_pairing c (fun j ↦ ν (P.coroot j)) hdom j hj hνj

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.one_lt_positive_coroot_pairing_outside_levi

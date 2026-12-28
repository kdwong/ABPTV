import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardFactorization
import TauCeti.LinearAlgebra.RootSystem.Positive

/-! # The positive real chamber of a parabolic -/

noncomputable section

open RootPairing TauCeti

namespace Langlands.RealCoveringGroups

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) (b : P.Base)

/-- The real part vanishes on the simple coroots of the Levi and is
strictly positive on the other simple coroots.

Blueprint: unitary_shimura.positive_parameter
-/
def IsParabolicallyPositive (J : Set ι) (ν : Y →ₗ[ℝ] ℝ) : Prop :=
  J ⊆ b.support ∧ (∀ i ∈ J, ν (P.coroot i) = 0) ∧
    ∀ i ∈ b.support, i ∉ J → 0 < ν (P.coroot i)

namespace IsParabolicallyPositive

variable {P b} {J : Set ι} {ν : Y →ₗ[ℝ] ℝ} (h : IsParabolicallyPositive P b J ν)

include h

omit [Fintype ι] in
/-- A positive multiple of a positive parameter is positive.

Blueprint: unitary_shimura.positive_parameter
-/
theorem smul {δ : ℝ} (hd : 0 < δ) : IsParabolicallyPositive P b J (δ • ν) := by
  refine ⟨h.1, fun i hi ↦ ?_, fun i hi hj ↦ ?_⟩
  · rw [LinearMap.smul_apply, h.2.1 i hi, smul_zero]
  · exact mul_pos hd (h.2.2 i hi hj)

omit [Fintype ι] in
/-- Nonnegativity on each simple coroot.

Blueprint: unitary_shimura.positive_parameter
-/
theorem simple (i) (hi : i ∈ b.support) : 0 ≤ ν (P.coroot i) := by
  by_cases hj : i ∈ J
  · exact le_of_eq (h.2.1 i hj).symm
  · exact (h.2.2 i hi hj).le

variable [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]

/-- A positive root has nonnegative parameter.

Blueprint: unitary_shimura.positive_parameter
-/
theorem nonneg {i : ι} (hi : b.IsPos i) : 0 ≤ ν (P.coroot i) := by
  obtain ⟨c, _, hc⟩ := exists_coroot_eq_sum_nat_of_mem_posRoots P b hi
  rw [hc, map_sum]
  exact Finset.sum_nonneg fun j hj ↦ by
    rw [map_nsmul, nsmul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (h.simple j hj)

/-- Off the Levi coroot span strict positivity holds.

Blueprint: unitary_shimura.positive_parameter
-/
theorem outside {i : ι} (hi : b.IsPos i)
    (hout : P.coroot i ∉ Submodule.span ℝ (P.coroot '' J)) : 0 < ν (P.coroot i) := by
  obtain ⟨c, _, hc⟩ := exists_coroot_eq_sum_nat_of_mem_posRoots P b hi
  have hex : ∃ j ∈ b.support, c j ≠ 0 ∧ j ∉ J := by
    by_contra! h₀
    apply hout
    rw [hc]
    apply Submodule.sum_mem
    intro j hj
    by_cases hz : c j = 0
    · simp [hz]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, h₀ j hj hz, rfl⟩)
  obtain ⟨j, hj, hn, hj'⟩ := hex
  rw [hc, map_sum]
  simp only [map_nsmul, nsmul_eq_mul]
  exact Finset.sum_pos' (fun k hk ↦ mul_nonneg (Nat.cast_nonneg _) (h.simple k hk))
    ⟨j, hj, mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (h.2.2 j hj hj')⟩

/-- Exactly the positive roots of the Levi have parameter zero.

Blueprint: unitary_shimura.positive_parameter
-/
theorem zero_iff {i : ι} (hi : b.IsPos i) :
    ν (P.coroot i) = 0 ↔ P.coroot i ∈ Submodule.span ℝ (P.coroot '' J) := by
  refine ⟨fun h₀ ↦ by_contra fun hout ↦ (h.outside hi hout).ne' h₀, fun hx ↦ ?_⟩
  have hl : Submodule.span ℝ (P.coroot '' J) ≤ LinearMap.ker ν := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact h.2.1 j hj
  exact hl hx

/-- Every transformed rank one parameter of a reduced word is positive
if the inversion set avoids the positive roots of the Levi.

Blueprint: unitary_shimura.positive_parameter
-/
theorem factor (l : List b.support)
    (hl : (inversions P b (wordProd P b l)).ncard = l.length)
    (hout : ∀ i ∈ inversions P b (wordProd P b l),
      P.coroot i ∉ Submodule.span ℝ (P.coroot '' J)) :
    ∀ f ∈ reducedWeylFactors P b l, 0 < ν (P.coroot f.2) := by
  intro f hf
  have hi := reducedWeylFactors_mem_inversions P b l hl f hf
  exact h.outside hi.1 (hout _ hi)

end IsParabolicallyPositive

end Langlands.RealCoveringGroups

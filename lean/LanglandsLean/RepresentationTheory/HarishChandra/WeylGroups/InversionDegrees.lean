import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedHalfSum

/-! # Inversion powers grouped by indivisible roots -/

noncomputable section

open scoped Classical
open Module RootPairing TauCeti

namespace Langlands.RealCoveringGroups.Bruhat

variable {ι X Y S : Type*} [Fintype ι] [Fintype S]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P : RootPairing ι ℝ X Y} {b : P.Base} {m : ι → ℝ} {w : P.weylGroup}

set_option maxHeartbeats 950000 in
/-- Each inversion basis vector contributes once to the change of
half sum. Further inverse powers contribute a positive-root sum.

Blueprint: unitary_shimura.inversion_degrees
-/
theorem inversion_degrees (x : Dual ℝ X) (α : S → ι) (r k : S → ℕ)
    (hα : ∀ j, α j ∈ inversions P b w⁻¹)
    (hm : ∀ i, (∑ j with α j = i, (r j : ℝ)) =
      if i ∈ inversions P b w⁻¹ then m i else 0) :
    ∃ β : ι → ℕ, (∀ i, β i ≠ 0 → b.IsPos i) ∧
      (∑ j, ((k j : ℂ) + 1) * (((r j : ℝ) * x (P.root (α j)) : ℝ) : ℂ)) =
        ((x (inversionShift P b m w) + ∑ i, (β i : ℝ) * x (P.root i) : ℝ) : ℂ) := by
  let β := fun i ↦ ∑ j with α j = i, k j * r j
  refine ⟨β, ?_, ?_⟩
  · intro i hi
    by_contra h
    refine hi (Finset.sum_eq_zero fun j hj ↦ False.elim (h ?_))
    rw [← (Finset.mem_filter.mp hj).2]
    exact (hα j).1
  have ht (q : S → ℝ) :
      (∑ j, q j * x (P.root (α j))) =
        ∑ i, (∑ j with α j = i, q j) * x (P.root i) := by
    rw [← Finset.sum_fiberwise Finset.univ α]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  have hs : (∑ j, (r j : ℝ) * x (P.root (α j))) = x (inversionShift P b m w) := by
    rw [ht,inversionShift,map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hm]
    split <;> simp
  have he : (∑ j, ((k j : ℝ) * r j) * x (P.root (α j))) =
      ∑ i, (β i : ℝ) * x (P.root i) := by
    rw [ht]
    simp [β]
  rw [← hs, ← he, ← Finset.sum_add_distrib, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

end Langlands.RealCoveringGroups.Bruhat

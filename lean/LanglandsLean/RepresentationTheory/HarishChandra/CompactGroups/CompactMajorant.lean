import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Finite sums of nonnegative functions on compact subsets -/

noncomputable section

open Set

namespace Langlands.HarishChandra.Jacquet

variable {L I : Type*} [TopologicalSpace L]

/-- Positive multiples on a finite subcover dominate any continuous function.

Blueprint: harish_chandra.compact_majorant
-/
theorem compact_majorant {T : Set L} (ht : IsCompact T) (F : L → ℝ) (hf : Continuous F)
    (p : I → L → ℝ) (hc : ∀ i, Continuous (p i))
    (hp : ∀ i, ∀ x ∈ T, 0 ≤ p i x) (hh : ∀ x ∈ T, ∃ i, 0 < p i x) :
    ∃ s : Finset (I × ℕ), ∀ x ∈ T, F x < ∑ a ∈ s, (a.2 : ℝ) * p a.1 x := by
  classical
  let q (a : I × ℕ) (x) := (a.2 : ℝ) * p a.1 x
  have hq (a : I × ℕ) : Continuous (q a) := continuous_const.mul (hc _)
  let U (a : I × ℕ) := {x | F x < q a x}
  have hu : T ⊆ ⋃ a, U a := by
    intro x hx
    obtain ⟨i,hi⟩ := hh x hx
    obtain ⟨n,hn⟩ := exists_nat_gt (F x / p i x)
    exact mem_iUnion.mpr ⟨(i,n),(div_lt_iff₀ hi).mp hn⟩
  obtain ⟨s,hs⟩ := ht.elim_finite_subcover U (fun a ↦ isOpen_lt hf (hq a)) hu
  refine ⟨s,fun x hx ↦ ?_⟩
  obtain ⟨a,ha,he⟩ := mem_iUnion₂.mp (hs hx)
  exact lt_of_lt_of_le he (Finset.single_le_sum
    (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hp i.1 x hx)) ha)

end Langlands.HarishChandra.Jacquet

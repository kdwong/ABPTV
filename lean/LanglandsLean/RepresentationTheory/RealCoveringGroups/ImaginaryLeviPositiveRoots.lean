import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationKernelLieAlgebra

/-! # Positive-root half-sums for a dominant imaginary parameter -/

noncomputable section

open LieAlgebra LieModule
open scoped BigOperators Classical

namespace Langlands.RealCoveringGroups

/-- For a dominant imaginary parameter the positive roots are the disjoint
union of the positive roots of the Levi and the roots of its unipotent
radical. The complementary sum indexed by linear forms agrees with the
sum indexed by roots with strictly positive imaginary coroot value.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem imaginaryLevi_positiveRoots_partition
    {V : Type*} [LieRing V] [LieAlgebra ℝ V] [FiniteDimensional ℝ V] [IsKilling ℝ V]
    (a : LieSubalgebra ℝ V) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a V]
    (ν : a →ₗ[ℝ] ℂ) (b : (IsKilling.rootSystem a).Base)
    (hdom : ∀ α ∈ b.support, 0 ≤ (ν (IsKilling.coroot α.1)).im) :
    let value (α : a.root) := (ν (IsKilling.coroot α.1)).im
    let e := (IsKilling.rootSystem a).root
    let positive := (Finset.univ.filter b.IsPos).map e
    let levi := (Finset.univ.filter fun α ↦ b.IsPos α ∧ value α = 0).map e
    let radical := (Finset.univ.filter fun α ↦ 0 < value α).map e
    Disjoint levi radical ∧ levi ∪ radical = positive ∧
      (∑ α ∈ radical, α) = ∑ α : {α : a.root // 0 < value α}, e α.1 := by
  intro value e positive levi radical
  have hnn (α : a.root) := imaginaryParameter_coroot_nonneg_iff_positive_or_vanishing_span a ν b hdom α
  have hpos (α : a.root) (h : 0 < value α) : b.IsPos α := by
    rcases (hnn α).mp h.le with hα | hα
    · exact hα
    · exact (h.ne' ((coroot_mem_span_vanishing_simple_iff b ν hdom α).mp hα)).elim
  refine ⟨?_, ?_, ?_⟩
  · apply (Finset.disjoint_map e).mpr
    apply Finset.disjoint_left.mpr
    intro α hl hr
    have hz := ((Finset.mem_filter.mp hl).2).2
    exact (Finset.mem_filter.mp hr).2.ne' hz
  · dsimp only [levi, radical, positive]
    rw [← Finset.map_union]
    congr 1
    ext α
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hpos α h
    · intro h
      rcases ((hnn α).mpr (Or.inl h)).eq_or_lt with hz | hp
      · exact Or.inl ⟨h, hz.symm⟩
      · exact Or.inr hp
  · dsimp only [radical]
    rw [Finset.sum_map]
    have he := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset a.root))
      (p := fun α : a.root ↦ 0 < value α) (fun α ↦ e α)
    have hu : (Finset.univ : Finset a.root).subtype (fun α ↦ 0 < value α) =
        (Finset.univ : Finset {α : a.root // 0 < value α}) := by
      ext α
      simp
    rw [hu] at he
    exact he.symm

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.HarishChandra.Families.FactorSections
import Mathlib.Tactic.LinearCombination

/-! # Countable exceptional sets of weights -/

namespace Langlands.HarishChandra.Jacquet

variable {I : Type*} {D : Set ℂ}

/-- Remove simultaneously all countable loci in a countable family.

Blueprint: harish_chandra.persistent_weights
-/
theorem uncountable_occurrences [Countable I] (hD : ¬D.Countable) (F : ℂ → I → Prop) :
    ∃ D' ⊆ D, ¬D'.Countable ∧
      ∀ z ∈ D', ∀ i, F z i → ¬{u ∈ D | F u i}.Countable := by
  let J := {i : I | {u ∈ D | F u i}.Countable}
  let B := ⋃ i : J, {z ∈ D | F z i.val}
  have hb : B.Countable := Set.countable_iUnion (fun i : J ↦ i.property)
  refine ⟨D \ B,Set.sdiff_subset,fun hc ↦ hD ((hc.union hb).mono ?_),?_⟩
  · intro z hz
    by_cases h : z ∈ B
    · exact Or.inr h
    exact Or.inl ⟨hz,h⟩
  · intro z hz i hi hc
    exact hz.2 (Set.mem_iUnion.mpr ⟨⟨i,hc⟩,hz.1,hi⟩)

/-- Equality on uncountably many points identifies both coefficients.

Blueprint: harish_chandra.persistent_weights
-/
theorem affine_identity (hD : ¬D.Countable) {a b c d : ℂ}
    (h : ∀ z ∈ D, a + z * b = c + z * d) : a = c ∧ b = d := by
  have h' : D.Infinite := fun hf ↦ hD hf.countable
  obtain ⟨x,hx⟩ := h'.nonempty
  obtain ⟨y,hy,hyx⟩ := h'.exists_notMem_finite (Set.finite_singleton x)
  have hxy : x ≠ y := Ne.symm (show y ≠ x from hyx)
  have hb : (x-y)*(b-d) = 0 := by linear_combination h x hx - h y hy
  have he := (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr hxy)
  have he' := h x hx
  rw [sub_eq_zero.mp he] at he'
  exact ⟨add_right_cancel he',sub_eq_zero.mp he⟩

end Langlands.HarishChandra.Jacquet

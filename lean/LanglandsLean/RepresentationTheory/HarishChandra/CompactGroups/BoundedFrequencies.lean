import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # A finite list of integral squares -/

noncomputable section

namespace Langlands.HarishChandra.Casimir

/-- The same list works for every integral frequency up to the given bound.

Blueprint: harish_chandra.bounded_frequencies
-/
theorem finite_squares (B : ℝ) :
    ∃ L : List ℝ, ∀ r : ℝ, 0 ≤ r → (∃ n : ℤ, Real.sqrt r = (n : ℝ)) →
      Real.sqrt r ≤ B → r ∈ L := by
  obtain ⟨N,hN⟩ := exists_nat_gt B
  refine ⟨(List.range N).map (fun n : ℕ ↦ (n : ℝ)^2),?_⟩
  rintro r hr ⟨n,hn⟩ h
  have hp : (0 : ℝ) ≤ n := hn ▸ Real.sqrt_nonneg r
  have he : (n.toNat : ℝ) = Real.sqrt r := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by exact_mod_cast hp),hn]
  refine List.mem_map.mpr ⟨n.toNat,List.mem_range.mpr ?_,by rw [he,Real.sq_sqrt hr]⟩
  have hx : (n.toNat : ℝ) < N := he.symm ▸ h.trans_lt hN
  exact_mod_cast hx

end Langlands.HarishChandra.Casimir

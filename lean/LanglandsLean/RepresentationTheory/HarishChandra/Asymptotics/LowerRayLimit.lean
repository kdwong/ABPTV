import Mathlib.Analysis.Complex.Basic

/-! # A finite set of affine exponents at a wall -/

noncomputable section

namespace Langlands.HarishChandra.Jacquet

/-- The imaginary part of the distinguished weight is preserved
when the grading approaches a wall.

Blueprint: harish_chandra.lower_ray_limit
-/
theorem lower_ray_limit {S : Set (ℂ × ℂ)} (hS : S.Finite) {χ δ : ℂ}
    (h : ∀ t : ℝ, 0 < t → ∃ z ∈ S, ∃ r : ℝ, 0 ≤ r ∧
      z.1 + t * z.2 = χ + t * δ - r) :
    ∃ z ∈ S, ∃ r : ℝ, 0 ≤ r ∧ z.1 = χ - r := by
  let D (z : ℂ × ℂ) (t : ℝ) := χ + t * δ - (z.1 + t * z.2)
  let F (z : ℂ × ℂ) := {t : ℝ | (D z t).im = 0} ∩ {t : ℝ | 0 ≤ (D z t).re}
  have hc : IsClosed (⋃ z ∈ hS.toFinset, F z) := by
    apply isClosed_biUnion_finset
    intro z _
    have hD : Continuous (D z) := by unfold D; fun_prop
    exact (isClosed_eq (Complex.continuous_im.comp hD) continuous_const).inter (isClosed_le continuous_const (Complex.continuous_re.comp hD))
  have hi : Set.Ioi (0 : ℝ) ⊆ ⋃ z ∈ hS.toFinset, F z := by
    intro t ht
    obtain ⟨z,hz,r,hr,he⟩ := h t ht
    have hd : D z t = (r : ℂ) := by unfold D; rw [he,sub_sub_cancel]
    refine Set.mem_iUnion₂.mpr ⟨z,hS.mem_toFinset.mpr hz,?_⟩
    change (D z t).im = 0 ∧ 0 ≤ (D z t).re
    rw [hd,Complex.ofReal_im,Complex.ofReal_re]
    exact ⟨rfl,hr⟩
  have h₀ : 0 ∈ closure (Set.Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact Set.self_mem_Ici
  obtain ⟨z,hz,hf⟩ := Set.mem_iUnion₂.mp (closure_minimal hi hc h₀)
  have he : (D z 0).im = 0 := hf.1
  refine ⟨z,hS.mem_toFinset.mp hz,(D z 0).re,hf.2,?_⟩
  have hd : ((D z 0).re : ℂ) = D z 0 := Complex.ext (Complex.ofReal_re _)
    ((Complex.ofReal_im _).trans he.symm)
  rw [hd]
  simp [D]

end Langlands.HarishChandra.Jacquet

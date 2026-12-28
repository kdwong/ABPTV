import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ResolventForms

/-! # Separation of an ordinary form from the transpose images -/

noncomputable section

open Module Filter Topology

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : End ℂ V} {p : Seminorm ℂ V}

/-- Some approximant does not satisfy the uniform resolvent estimate.

Blueprint: harish_chandra.resolvent_separation
-/
theorem resolvent_separation {R : ℝ} (hR : 0 < R)
    (ha : ∀ h : ℝ, 0 ≤ h → ∀ x, p x ≤ p (x + (h : ℂ) • A x))
    (hd : ∀ x, Tendsto (fun n : ℕ ↦ (R / ((n+1 : ℕ) : ℝ))^(n+1) * p ((A^(n+1)) x))
      atTop (𝓝 0))
    (q : Dual ℂ V) (hq : q ≠ 0) (hz : ∀ v, q (A v) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ x, ‖q x‖ ≤ C * p x)
    (W : Submodule ℂ (Dual ℂ V))
    (hw : ∀ ε : ℝ, 0 < ε → ∃ f ∈ W, ∀ v, ‖q v - f v‖ ≤ ε * p v) :
    ¬ W ≤ resolventForms A p := by
  intro h
  apply hq
  apply LinearMap.ext
  intro v
  by_contra hne
  have hpos : 0 < ‖q v‖ := norm_pos_iff.mpr hne
  have hp := apply_nonneg p v
  let ε := ‖q v‖ / (2 * p v + 1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨f,hf,hb⟩ := hw ε he
  obtain ⟨D,hD,hd'⟩ := h hf
  let t := D/ε + 1
  have ht : 0 < t := by unfold t; positivity
  have h₀ : D ≤ t * ε := by
    unfold t
    rw [add_mul,div_mul_cancel₀ _ he.ne',one_mul]
    exact le_add_of_nonneg_right he.le
  have hh (x : V) : ‖q (x + (t : ℂ) • A x)‖ ≤
      (ε+ε) * p (x + (t : ℂ) • A x) := by
    rw [map_add q, map_smul,hz,smul_zero,add_zero,add_mul]
    refine (show ‖q x‖ ≤ ‖q x - f x‖ + ‖f x‖ by
      simpa only [sub_add_cancel] using norm_add_le (q x - f x) (f x)).trans (add_le_add
      ((hb x).trans (mul_le_mul_of_nonneg_left (ha t ht.le x) he.le)) ?_)
    apply le_of_mul_le_mul_left _ ht
    rw [← mul_assoc]
    exact (hd' t ht x).trans (mul_le_mul_of_nonneg_right h₀ (apply_nonneg _ _))
  have h₁ := resolvent_dense hR ha hd ht q hC hc (add_nonneg he.le he.le) hh v
  have h₂ : ε * (2 * p v + 1) = ‖q v‖ := div_mul_cancel₀ _ (by positivity)
  linarith

end Langlands.HarishChandra.Jacquet

import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.ScaledBracket
import Mathlib.Data.Finset.Max

/-! # Normalizing the restriction of a finite family of forms -/

noncomputable section

namespace Langlands.HarishChandra.Casimir

variable {J W : Type*} [Fintype J] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {u : J → W} {b t d : ℝ}

/-- Rescale by the largest norm in a nonzero family.

Blueprint: harish_chandra.normalizing_form
-/
theorem normalizing_form (hu : ∃ j, u j ≠ 0) :
    ∃ (d : ℝ) (a : J), 0 < d ∧ ‖d • u a‖ = 1 ∧ ∀ j, ‖d • u j‖ ≤ 1 := by
  obtain ⟨j,hj⟩ := hu
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖u i‖)
    ⟨j,Finset.mem_univ j⟩
  have hp := (norm_pos_iff.mpr hj).trans_le (ha j (Finset.mem_univ j))
  have hi := inv_pos.mpr hp
  refine ⟨_,a,hi,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hi, inv_mul_cancel₀ hp.ne']
  intro k
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hi]
  exact (mul_le_mul_of_nonneg_left (ha k (Finset.mem_univ k)) hi.le).trans_eq
    (inv_mul_cancel₀ hp.ne')

/-- Estimate for a finite linear combination after the common normalization.

Blueprint: harish_chandra.normalizing_form
-/
theorem restricted_error (hu : ∀ j, ‖d • u j‖ ≤ 1) (ht : 0 ≤ t)
    {a : J} {v : W} {Y : Module.End ℝ W} {e : J → ℝ}
    (he : v - Y (u a) = ∑ j, e j • u j) (hb : (∑ j, |e j|) ≤ b) :
    ‖t • (d • v) - (t • Y) (d • u a)‖ ≤ t * b := by
  rw [LinearMap.smul_apply, map_smul, ← smul_sub, ← smul_sub, he, norm_smul,
    Real.norm_eq_abs,abs_of_nonneg ht]
  refine mul_le_mul_of_nonneg_left ?_ ht
  simpa only [Finset.smul_sum, smul_comm _ d] using
    (combination_bound (w := fun j ↦ d • u j) hb hu)

end Langlands.HarishChandra.Casimir

import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RegularOperator
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Algebra

/-! # Short paths on a compact real form -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {R J : Type*} [CommRing R] [Algebra ℂ R] [Fintype J]

open Filter Set Topology

variable {L : Type*} [TopologicalSpace L]

/-- Tangency to real curves and velocities of arbitrarily short paths
in a fixed family of compact directions.

Blueprint: harish_chandra.compact_directions
-/
structure CompactDirections (r : R →ₐ[ℂ] C(L,ℂ)) (e : L) (D : J → Derivation ℂ R R) :
    Prop where
  tangent : ∀ k j, ∃ γ : ℝ → L, γ 0 = k ∧
    ∀ f, HasDerivAt (fun t ↦ r f (γ t)) (r (D j f) k) 0
  paths : ∀ U ∈ 𝓝 e, ∀ δ : ℝ, 0 < δ → ∀ᶠ k in 𝓝 e,
    ∃ (γ : ℝ → L) (w : ℝ → J → ℂ), γ 0 = e ∧ γ 1 = k ∧
      ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ U ∧ ∑ j, ‖w t j‖ ≤ δ ∧
        ∀ f, HasDerivAt (fun u ↦ r f (γ u)) (∑ j, w t j * r (D j f) (γ t)) t

variable {r : R →ₐ[ℂ] C(L,ℂ)} {e : L} {D : J → Derivation ℂ R R}

/-- The mean value inequality on the short compact paths.

Blueprint: harish_chandra.compact_oscillation
-/
theorem CompactDirections.oscillation (h : CompactDirections r e D) {U : Set L} (hu : U ∈ 𝓝 e)
    {δ : ℝ} (hd : 0 < δ) : ∀ᶠ k in 𝓝 e, ∀ (f : R) (M : ℝ), 0 ≤ M →
      (∀ x ∈ U, ∀ j, ‖r (D j f) x‖ ≤ M) → ‖r f e - r f k‖ ≤ δ * M := by
  filter_upwards [h.paths U hu δ hd] with k hk
  obtain ⟨γ,w,he,hk,hg⟩ := hk
  intro f M hm hf
  let F := fun t ↦ r f (γ t)
  let H := fun t ↦ ∑ j, w t j * r (D j f) (γ t)
  have hh (t) (ht : t ∈ Icc (0:ℝ) 1) : ‖H t‖ ≤ δ * M := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hg t ht).2.1 hm)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hf _ (hg t ht).1 _) (norm_nonneg _)
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := H)
    (fun t ht ↦ ((hg t ht).2.2 f).hasDerivWithinAt) hh (convex_Icc _ _)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [norm_sub_rev]
  simpa only [F,he,hk,sub_zero,norm_one,mul_one] using hb

end Langlands.HarishChandra.Jacquet

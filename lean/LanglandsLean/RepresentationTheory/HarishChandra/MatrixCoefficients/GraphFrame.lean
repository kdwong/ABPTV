import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactDirections
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactDensity
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A transverse family of derivatives at the identity -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {R J : Type*} [CommRing R] [Algebra ℂ R] [Fintype J]

open Filter Set Topology

variable {L : Type*} [TopologicalSpace L]

open scoped Matrix

variable [DecidableEq J] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {F : V →ₗ[ℂ] R} {B : J → End ℂ V} {D : J → Derivation ℂ R R}
  {b : J → R} {c : Matrix J J R}
  (hB : ∀ i v, F (B i v) = regularOperator (b i) (regularField D (c i)) (F v))

include hB

/-- Clearing the determinant expresses each compact derivative in terms of
the graph derivatives.

Blueprint: harish_chandra.graph_frame
-/
theorem frame_identity (j : J) (v : V) :
    c.det * D j (F v) = ∑ i, c.adjugate j i * (F (B i v) - b i * F v) := by
  let x : J → R := fun s ↦ D s (F v)
  have h (i : J) : F (B i v) - b i * F v = (c *ᵥ x) i := by
    rw [hB]
    change b i * F v + regularField D (c i) (F v) - b i * F v = _
    rw [add_sub_cancel_left,regularField_apply]
    rfl
  simp_rw [h]
  change _ = (c.adjugate *ᵥ c *ᵥ x) j
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  rfl

variable [CompactSpace L] {r : R →ₐ[ℂ] C(L,ℂ)} {e : L}
  (he : r c.det e ≠ 0) (P : V → ℝ)
  (hp : ∀ v k, ‖r (F v) k‖ ≤ P v)
  (hf : ∀ i v k, ‖r (F (B i v)) k‖ ≤ P v)

include he hp hf

/-- The compact derivatives are bounded on a common neighborhood.

Blueprint: harish_chandra.graph_frame
-/
theorem frame_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in 𝓝 e, ∀ v j, ‖r (D j (F v)) k‖ ≤ C * P v := by
  let M (j : J) := ∑ i, ‖r (c.adjugate j i)‖ * (1+‖r (b i)‖)
  have hM (j) : 0 ≤ M j := Finset.sum_nonneg fun i _ ↦ by positivity
  let C := 1 + ∑ j, M j
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun j _ ↦ hM j))
  let a := ‖r c.det e‖ / 2
  have ha : 0 < a := half_pos (norm_pos_iff.mpr he)
  refine ⟨C/a,div_pos hC ha,?_⟩
  have h₀ : ∀ᶠ k in 𝓝 e, a < ‖r c.det k‖ :=
    (r c.det).continuous.norm.continuousAt.eventually
      (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr he)))
  filter_upwards [h₀] with k hk
  intro v j
  have hp₀ : 0 ≤ P v := (norm_nonneg _).trans (hp v k)
  rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm _ a]
  refine (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)).trans ?_
  rw [← norm_mul,← ContinuousMap.mul_apply,← map_mul,frame_identity hB,map_sum,
    ContinuousMap.sum_apply]
  have h₁ : M j ≤ C :=
    (Finset.single_le_sum (f := M) (fun i _ ↦ hM i) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h₁ hp₀))
  unfold M
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [map_mul,ContinuousMap.mul_apply,norm_mul,mul_assoc]
  refine mul_le_mul ((r _).norm_coe_le_norm k) ?_ (norm_nonneg _) (norm_nonneg _)
  rw [map_sub,ContinuousMap.sub_apply,add_mul,one_mul,map_mul,ContinuousMap.mul_apply]
  exact (norm_sub_le _ _).trans (add_le_add (hf i v k)
    (by
      rw [norm_mul]
      exact mul_le_mul ((r (b i)).norm_coe_le_norm k) (hp v k) (norm_nonneg _) (norm_nonneg _)))

/-- Uniform continuity of the evaluations in the graph seminorm at the identity.

Blueprint: harish_chandra.graph_frame
-/
theorem graph_oscillation (h : CompactDirections r e D) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ k in 𝓝 e, ∀ v, ‖r (F v) e - r (F v) k‖ ≤ δ * P v := by
  obtain ⟨C,hC,hk⟩ := frame_bound hB he P hp hf
  filter_upwards [h.oscillation hk (div_pos hd hC)] with k hk'
  intro v
  have hp₀ := (norm_nonneg _).trans (hp v k)
  have h' := hk' (F v) (C*P v) (mul_nonneg hC.le hp₀) (fun x hx j ↦ hx v j)
  rwa [← mul_assoc,div_mul_cancel₀ _ hC.ne'] at h'

end Langlands.HarishChandra.Jacquet

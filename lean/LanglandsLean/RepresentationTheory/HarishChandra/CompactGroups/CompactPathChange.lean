import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactDirections

/-! # A finite change of direction along short paths -/

noncomputable section

open Filter Set Topology Module

namespace Langlands.HarishChandra.Jacquet

variable {R L J I : Type*} [CommRing R] [Algebra ℂ R] [Fintype J] [Fintype I]
  [TopologicalSpace L] {r : R →ₐ[ℂ] C(L,ℂ)} {e : L} {D : J → Derivation ℂ R R}
  {E : I → Derivation ℂ R R}

set_option maxHeartbeats 1300000 in
/-- A family of tangent directions spanning the old ones has the short path property.

Blueprint: harish_chandra.compact_path_change
-/
theorem CompactDirections.change (h : CompactDirections r e D) (c : J → I → ℂ)
    (hc : ∀ j f, D j f = ∑ i, c j i • E i f)
    (ht : ∀ k i, ∃ γ : ℝ → L, γ 0 = k ∧
      ∀ f, HasDerivAt (fun t ↦ r f (γ t)) (r (E i f) k) 0) :
    CompactDirections r e E := by
  refine ⟨ht,fun U hu δ hd ↦ ?_⟩
  let B := (∑ j, ∑ i, ‖c j i‖) + 1
  have hb : 0 < B := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ norm_nonneg _) zero_lt_one
  have hj (j) : ∑ i, ‖c j i‖ ≤ B := le_trans (Finset.single_le_sum
    (f := fun j ↦ ∑ i, ‖c j i‖)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j))
    (le_add_of_nonneg_right zero_le_one)
  filter_upwards [h.paths U hu (δ/B) (div_pos hd hb)] with k hk
  obtain ⟨γ,w,h₀,h₁,hw⟩ := hk
  refine ⟨γ,fun t i ↦ ∑ j, w t j * c j i,h₀,h₁,fun t ht ↦ ?_⟩
  obtain ⟨hp,hm,he⟩ := hw t ht
  refine ⟨hp,?_,fun f ↦ ?_⟩
  · refine le_trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _) ?_
    rw [Finset.sum_comm]
    refine le_trans ?_ ((le_div_iff₀ hb).mp hm)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [norm_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hj j) (norm_nonneg _)
  · have hf := he f
    simp only [hc,map_sum,map_smul,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
      smul_eq_mul,Finset.mul_sum,← mul_assoc] at hf
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact hf

end Langlands.HarishChandra.Jacquet

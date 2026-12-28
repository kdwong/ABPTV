import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.LieGroupExponentialLocal
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Local exponential coordinates in an arbitrary spanning family -/

noncomputable section

open scoped Manifold ContDiff Topology
open Filter Set

namespace Langlands.RealCoveringGroups

variable {E H C J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group C] [TopologicalSpace C] [ChartedSpace H C] [LieGroup I ∞ C]
  [BoundarylessManifold I C] [T2Space C] [Fintype J]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Elements near the identity have small real exponential coordinates and
the exponential path stays in any prescribed neighborhood.

Blueprint: unitary_shimura.small_exponential_coordinates
-/
theorem small_exponential_coordinates (Y : J → GroupLieAlgebra I C)
    (hs : Submodule.span ℝ (Set.range Y) = ⊤)
    {U : Set C} (hu : U ∈ 𝓝 (1 : C)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k in 𝓝 (1 : C), ∃ (X : GroupLieAlgebra I C) (a : J → ℝ),
      lieGroupExp (I := I) X = k ∧ (∑ j, a j • Y j) = X ∧ (∑ j, ‖a j‖) ≤ δ ∧
      ∀ t ∈ Icc (0:ℝ) 1, lieGroupExp (I := I) (t • X) ∈ U := by
  obtain ⟨Φ,h₀,h₁,hΦ⟩ := exists_lieGroupExp_localHomeomorph (I := I) (G := C)
  have hi : (1 : C) ∈ Φ.target := h₁ ▸ Φ.map_source h₀
  have hl : Φ.symm 1 = 0 := by rw [← h₁,Φ.left_inv h₀]
  have h := Φ.continuousAt h₀
  have hm : Φ ⁻¹' U ∈ 𝓝 (0 : GroupLieAlgebra I C) :=
    h.preimage_mem_nhds (by rw [h₁]; exact hu)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (show Φ.source ∩ Φ ⁻¹' U ∈ 𝓝 (0 : E) from
    inter_mem (Φ.open_source.mem_nhds h₀) hm)
  let T := Fintype.linearCombination ℝ Y
  obtain ⟨s,hs'⟩ := T.exists_rightInverse_of_surjective
    (show LinearMap.range T = ⊤ by rw [Fintype.range_linearCombination,hs])
  have cs : Continuous (s : E → J → ℝ) :=
    (show E →ₗ[ℝ] J → ℝ from s).continuous_of_finiteDimensional
  have hc : Continuous (fun x : E ↦ ∑ j, ‖s x j‖) :=
    continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).comp cs).norm
  have hv : ∀ᶠ x : E in 𝓝 0, (∑ j, ‖s x j‖) < δ :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa using hd))
  have ht : Tendsto Φ.symm (𝓝 1) (𝓝 (0 : E)) := by
    simpa only [hl] using (Φ.symm.continuousAt hi).tendsto
  filter_upwards [Φ.open_target.mem_nhds hi,ht.eventually hv,ht.eventually
    (Metric.ball_mem_nhds (0 : E) hε)] with k hk hk' hb
  refine ⟨Φ.symm k,s (Φ.symm k),(hΦ (Φ.map_target hk)).trans (Φ.right_inv hk),
    DFunLike.congr_fun hs' _,hk'.le,?_⟩
  intro t hte
  let x : E := Φ.symm k
  have hx : x ∈ Metric.ball (0 : E) ε := hb
  have htx : t • x ∈ Metric.ball (0 : E) ε := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hte.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hte.2)
      (by simpa only [Metric.mem_ball,dist_zero_right] using hx)
  have ha : t • Φ.symm k ∈ Φ.source ∩ Φ ⁻¹' U := he htx
  rw [hΦ ha.1]
  exact ha.2

end Langlands.RealCoveringGroups

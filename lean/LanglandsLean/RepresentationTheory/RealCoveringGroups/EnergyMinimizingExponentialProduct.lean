import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmallEnergyExponentialProduct
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # A minimizing product of exponentials -/

noncomputable section

open scoped ContDiff Manifold Topology
open Metric Set

namespace Langlands.RealCoveringGroups

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- Some finite product of exponentials with logarithms in the open ball
minimizes the total quadratic energy among products with the same number
of logarithms in the closed ball and the same group element.

Blueprint: unitary_shimura.energy_minimizing_exponential_product
-/
theorem exists_energy_minimizing_exponential_product_of_mem_connectedComponent
    (B : LinearMap.BilinForm ℝ E) (hB : ∀ X ≠ 0, 0 < B X X) (g : G)
    (hg : g ∈ connectedComponent (1 : G))
    (r : ℝ) (hr : 0 < r) :
    ∃ l : List E, (∀ X ∈ l, X ∈ ball (0 : E) r) ∧
      (l.map (fun X ↦ lieGroupExp (I := I) X)).prod = g ∧
      ∀ k : List E, k.length = l.length → (∀ X ∈ k, X ∈ closedBall (0 : E) r) →
        (k.map (fun X ↦ lieGroupExp (I := I) X)).prod = g →
        (l.map (fun X ↦ B X X)).sum ≤ (k.map (fun X ↦ B X X)).sum := by
  let : ContinuousMul G := continuousMul_of_contMDiffMul I ∞
  let f (X : E) : G := lieGroupExp (I := I) X
  let Q (X : E) := B X X
  have hf : Continuous f := (contMDiff_lieGroupExp (I := I) (G := G)).continuous
  have hQ : Continuous Q := by
    let b := B.toContinuousBilinearMap
    exact (b.continuous.comp continuous_id).clm_apply continuous_id
  have hpos : ∀ X ∈ sphere (0 : E) r, 0 < Q X := by
    intro X hX
    apply hB
    rintro rfl
    have hz : (0 : ℝ) = r := by simpa only [mem_sphere, dist_self] using hX
    exact (ne_of_gt hr) hz.symm
  obtain ⟨δ, hδ, hbound⟩ :=
    (isCompact_sphere (0 : E) r).exists_forall_le' hQ.continuousOn hpos
  obtain ⟨s, hsU, hsprod, hsQ⟩ := exists_exponential_product_sum_energy_lt_of_mem_connectedComponent
    (I := I) B (ball (0 : E) r) (ball_mem_nhds _ hr) g hg δ hδ
  let n := s.length
  let P (v : Fin n → E) := ((List.ofFn v).map f).prod
  let F (v : Fin n → E) := ((List.ofFn v).map Q).sum
  let K : Set (Fin n → E) := (univ.pi (fun _ ↦ closedBall (0 : E) r)) ∩ P ⁻¹' {g}
  have hP : Continuous P := by
    simp only [P, List.ofFn_eq_map, List.map_map]
    exact continuous_list_prod _ (fun i _ ↦ hf.comp (continuous_apply i))
  have hF : Continuous F := by
    simp only [F, List.ofFn_eq_map, List.map_map]
    exact continuous_list_sum _ (fun i _ ↦ hQ.comp (continuous_apply i))
  have hK : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).inter_right
    (isClosed_singleton.preimage hP)
  have hs : s.get ∈ K := by
    constructor
    · intro i _
      exact ball_subset_closedBall (hsU _ (List.get_mem s i))
    · change ((List.ofFn s.get).map f).prod = g
      rwa [List.ofFn_get]
  obtain ⟨v, hv, hmin⟩ := hK.exists_isMinOn ⟨s.get, hs⟩ hF.continuousOn
  have hvprod : ((List.ofFn v).map f).prod = g := hv.2
  have hvδ : F v < δ := by
    apply lt_of_le_of_lt (hmin hs)
    change ((List.ofFn s.get).map Q).sum < δ
    rwa [List.ofFn_get]
  have hQnonneg (X : E) : 0 ≤ Q X := by
    by_cases h : X = 0
    · simp [h, Q]
    · exact (hB X h).le
  refine ⟨List.ofFn v, ?_, hvprod, ?_⟩
  · intro X hX
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hX
    have hc : v i ∈ closedBall (0 : E) r := hv.1 i (mem_univ _)
    change dist (v i) 0 ≤ r at hc
    change dist (v i) 0 < r
    apply lt_of_le_of_ne hc
    intro he
    have hb : δ ≤ Q (v i) := hbound _ he
    have hle : Q (v i) ≤ F v := by
      apply List.single_le_sum
      · intro a ha
        obtain ⟨Y, _, rfl⟩ := List.mem_map.mp ha
        exact hQnonneg Y
      · exact List.mem_map_of_mem (f := Q) hX
    exact (not_lt_of_ge (hb.trans hle)) hvδ
  · intro k hk hkU hkprod
    have hkn : k.length = n := hk.trans List.length_ofFn
    let w (i : Fin n) := k.get (Fin.cast hkn.symm i)
    have hwk : List.ofFn w = k := by
      apply List.ext_getElem
      · simpa only [List.length_ofFn] using hkn.symm
      · intro i hi hi'
        simp [w]
    have hw : w ∈ K := by
      constructor
      · intro i _
        exact hkU _ (List.get_mem k _)
      · change ((List.ofFn w).map f).prod = g
        rwa [hwk]
    have h := hmin hw
    change ((List.ofFn v).map Q).sum ≤ ((List.ofFn w).map Q).sum at h
    rwa [hwk] at h

/-- The energy-minimizing product in a connected group.

Blueprint: unitary_shimura.energy_minimizing_exponential_product
-/
theorem exists_energy_minimizing_exponential_product [ConnectedSpace G]
    (B : LinearMap.BilinForm ℝ E) (hB : ∀ X ≠ 0, 0 < B X X) (g : G)
    (r : ℝ) (hr : 0 < r) :
    ∃ l : List E, (∀ X ∈ l, X ∈ ball (0 : E) r) ∧
      (l.map (fun X ↦ lieGroupExp (I := I) X)).prod = g ∧
      ∀ k : List E, k.length = l.length → (∀ X ∈ k, X ∈ closedBall (0 : E) r) →
        (k.map (fun X ↦ lieGroupExp (I := I) X)).prod = g →
        (l.map (fun X ↦ B X X)).sum ≤ (k.map (fun X ↦ B X X)).sum :=
  exists_energy_minimizing_exponential_product_of_mem_connectedComponent B hB g
    (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact Set.mem_univ _) r hr

end Langlands.RealCoveringGroups

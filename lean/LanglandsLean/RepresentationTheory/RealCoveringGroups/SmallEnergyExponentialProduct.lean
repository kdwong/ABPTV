import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialPower
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LogarithmicEnergyVariation

/-! # Products of exponentials with arbitrarily small energy -/

noncomputable section

open scoped ContDiff Manifold Pointwise Topology
open Filter

namespace Langlands.RealCoveringGroups

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Every element of the identity component admits a finite product of
exponentials with logarithms in any neighborhood of zero and with total
quadratic energy below any positive bound.

Blueprint: unitary_shimura.small_energy_exponential_product
-/
theorem exists_exponential_product_sum_energy_lt_of_mem_connectedComponent
    (B : LinearMap.BilinForm ℝ E) (U : Set E) (hU : U ∈ 𝓝 (0 : E))
    (g : G) (hg : g ∈ connectedComponent (1 : G)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ l : List E, (∀ X ∈ l, X ∈ U) ∧
      (l.map (fun X ↦ lieGroupExp (I := I) X)).prod = g ∧
      (l.map (fun X ↦ B X X)).sum < δ := by
  let f (X : E) : G := lieGroupExp (I := I) X
  let Q (X : E) := B X X
  let S : Submonoid G :=
    { carrier := {z | ∀ ε > 0, ∃ l : List E,
          (∀ X ∈ l, X ∈ U) ∧ (l.map f).prod = z ∧ (l.map Q).sum < ε}
      one_mem' := by
        intro ε hε
        exact ⟨[], by simp, rfl, hε⟩
      mul_mem' := by
        intro z w hz hw ε hε
        obtain ⟨l, hlU, hl, hle⟩ := hz (ε / 2) (by positivity)
        obtain ⟨m, hmU, hm, hme⟩ := hw (ε / 2) (by positivity)
        refine ⟨l ++ m, ?_, ?_, ?_⟩
        · intro X hX
          rcases List.mem_append.mp hX with h | h
          · exact hlU X h
          · exact hmU X h
        · rw [List.map_append, List.prod_append, hl, hm]
        · rw [List.map_append, List.sum_append]
          linarith }
  have hS (X : E) : f X ∈ S := by
    intro ε hε
    let r (n : ℕ) := 1 / ((n : ℝ) + 1)
    have hr : Tendsto r atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hX : Tendsto (fun n ↦ r n • X) atTop (𝓝 (0 : E)) := by
      have hc : Tendsto (fun _ : ℕ ↦ X) atTop (𝓝 X) := tendsto_const_nhds
      simpa only [zero_smul] using hr.smul hc
    have hQ : Tendsto (fun n ↦ r n * Q X) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_mul] using hr.mul_const (Q X)
    have hU' : ∀ᶠ n in atTop, r n • X ∈ U := hX hU
    have hQ' : ∀ᶠ n in atTop, r n * Q X < ε := hQ (Iio_mem_nhds hε)
    obtain ⟨n, hnU, hnQ⟩ := (hU'.and hQ').exists
    let m := n + 1
    have hmr : (m : ℝ) * r n = 1 := by
      change ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1
      rw [Nat.cast_succ]
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    refine ⟨List.replicate m (r n • X), ?_, ?_, ?_⟩
    · intro Y hY
      rw [(List.mem_replicate.mp hY).2]
      exact hnU
    · rw [List.map_replicate, List.prod_replicate]
      change (lieGroupExp (I := I) (r n • X)) ^ m = lieGroupExp (I := I) X
      rw [← lieGroupExp_natCast_smul, smul_smul, hmr, one_smul]
    · rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
      change (m : ℝ) * B (r n • X) (r n • X) < ε
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rwa [← mul_assoc, hmr, one_mul]
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let U₀ := Subgroup.closure (Set.range f)
  obtain ⟨Φ, hΦ0, hΦ1, hΦ⟩ := exists_lieGroupExp_localDiffeomorph (I := I) (G := G)
  have htarget : Φ.target ⊆ (U₀ : Set G) := by
    intro y hy
    refine Subgroup.subset_closure ⟨Φ.symm y, ?_⟩
    exact (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
  have h1 : (1 : G) ∈ Φ.target := hΦ1 ▸ Φ.map_source hΦ0
  have hopen : IsOpen (U₀ : Set G) :=
    U₀.isOpen_of_mem_nhds (mem_of_superset (Φ.open_target.mem_nhds h1) htarget)
  have hgU : g ∈ U₀ :=
    IsClopen.connectedComponent_subset ⟨U₀.isClosed_of_isOpen hopen, hopen⟩ U₀.one_mem hg
  have hsub : Submonoid.closure (Set.range f ∪ (Set.range f)⁻¹) ≤ S := by
    apply Submonoid.closure_le.mpr
    intro z hz
    rcases hz with hz | hz
    · obtain ⟨X, rfl⟩ := hz
      exact hS X
    · obtain ⟨X, hX⟩ := Set.mem_inv.mp hz
      have he : f (-X) = z := by
        change lieGroupExp (I := I) (-X) = z
        rw [lieGroupExp_neg]
        change (f X)⁻¹ = z
        rw [hX, inv_inv]
      exact he ▸ hS (-X)
  rw [← Subgroup.closure_toSubmonoid] at hsub
  exact hsub hgU δ hδ

/-- Every element of a connected Lie group admits a finite product of
exponentials of arbitrarily small total quadratic energy.

Blueprint: unitary_shimura.small_energy_exponential_product
-/
theorem exists_exponential_product_sum_energy_lt [ConnectedSpace G]
    (B : LinearMap.BilinForm ℝ E) (U : Set E) (hU : U ∈ 𝓝 (0 : E))
    (g : G) (δ : ℝ) (hδ : 0 < δ) :
    ∃ l : List E, (∀ X ∈ l, X ∈ U) ∧
      (l.map (fun X ↦ lieGroupExp (I := I) X)).prod = g ∧
      (l.map (fun X ↦ B X X)).sum < δ :=
  exists_exponential_product_sum_energy_lt_of_mem_connectedComponent B U hU g
    (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact Set.mem_univ _) δ hδ

end Langlands.RealCoveringGroups

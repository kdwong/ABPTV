import LanglandsLean.RepresentationTheory.RealCoveringGroups.RadialLieExponentialDifferential
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # A minimizing product of exponentials -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open scoped ContDiff Manifold Topology

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]

local notation "𝔤" => GroupLieAlgebra I G
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IE" => 𝓘(ℝ, E)

set_option backward.isDefEq.respectTransparency false in
/-- The Lie exponential is a smooth local diffeomorphism at zero in the
underlying model space of the tangent Lie algebra.

Blueprint: unitary_shimura.logarithmic_energy_variation
-/
theorem exists_lieGroupExp_localDiffeomorph :
    ∃ Φ : PartialDiffeomorph IE I E G ∞, (0 : E) ∈ Φ.source ∧ Φ 0 = 1 ∧
      Set.EqOn (fun X : E ↦ lieGroupExp (I := I) (G := G) X) Φ Φ.source := by
  let e : E ≃L[ℝ] E := LieGroups.lieAlgebraModelEquiv (I := I) (G := G)
  obtain ⟨ψ, hzero, hone, hψ⟩ := LieGroups.exists_lieExp_localDiffeomorph_model (I := I) (G := G)
  let Φ := e.toDiffeomorph.toPartialDiffeomorph.trans ψ
  refine ⟨Φ, ?_, ?_, ?_⟩
  · change (0 : E) ∈ Set.univ ∩ e ⁻¹' ψ.source
    exact ⟨Set.mem_univ _, by simpa only [Set.mem_preimage, map_zero] using hzero⟩
  · change ψ (e 0) = 1
    rwa [map_zero]
  · intro X hX
    change X ∈ Set.univ ∩ e ⁻¹' ψ.source at hX
    change lieGroupExp (I := I) X = ψ (e X)
    have hx := hψ hX.2
    change LieGroups.lieExp (e.symm (e X)) = ψ (e X) at hx
    exact (congrArg LieGroups.lieExp (e.symm_apply_apply X)).symm.trans hx

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The first variation of a symmetric invariant quadratic energy is
twice the radial pairing with the left-translated exponential tangent.

Blueprint: unitary_shimura.logarithmic_energy_variation
-/
theorem hasDerivAt_logarithmic_energy
    (B : LinearMap.BilinForm ℝ 𝔤) (hs : B.IsSymm)
    (hB : ∀ g : G, ∀ X Y : 𝔤,
      B (LieGroups.lieAdjoint (I := I) g X) (LieGroups.lieAdjoint (I := I) g Y) = B X Y)
    (u : ℝ → E) (du : E) (hu : HasDerivAt u du 0) :
    HasDerivAt (fun t ↦ B (u t) (u t))
      (2 * B (u 0) (mfderiv IR I (fun t ↦ lieGroupExp (I := I) (-(u 0 : 𝔤)) *
        lieGroupExp (I := I) (G := G) (u t)) 0 (1 : ℝ))) 0 := by
  let X : E := u 0
  let a (t : ℝ) : E := X + t • du
  have ha : HasDerivAt a du 0 := by
    simpa only [a, id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const du).const_add X
  have ha0 : a 0 = X := by simp [a]
  let P (Z : E) := lieGroupExp (I := I) (-(X : 𝔤)) * lieGroupExp (I := I) (G := G) Z
  have hP : ContMDiff IE I ∞ P := contMDiff_const.mul contMDiff_lieGroupExp
  have hdiff : MDifferentiableAt IE I P X := hP.mdifferentiableAt (by simp)
  have hdu := mfderiv_comp_apply_of_eq (0 : ℝ) hdiff
    hu.hasFDerivAt.hasMFDerivAt.mdifferentiableAt (rfl : u 0 = X) (1 : ℝ)
  have hda := mfderiv_comp_apply_of_eq (0 : ℝ) hdiff
    ha.hasFDerivAt.hasMFDerivAt.mdifferentiableAt ha0 (1 : ℝ)
  have hdu' : mfderiv IR IE u 0 (1 : ℝ) = du := by
    rw [mfderiv_eq_fderiv]
    exact hu.deriv
  have hda' : mfderiv IR IE a 0 (1 : ℝ) = du := by
    rw [mfderiv_eq_fderiv]
    exact ha.deriv
  have hcomp : @Eq E (mfderiv IR I (P ∘ u) 0 (1 : ℝ))
      (mfderiv IR I (P ∘ a) 0 (1 : ℝ)) := by
    change @Eq E (mfderiv IR I (P ∘ u) 0 (1 : ℝ))
      (mfderiv IE I P X (mfderiv IR IE u 0 (1 : ℝ))) at hdu
    change @Eq E (mfderiv IR I (P ∘ a) 0 (1 : ℝ))
      (mfderiv IE I P X (mfderiv IR IE a 0 (1 : ℝ))) at hda
    rw [hdu'] at hdu
    rw [hda'] at hda
    exact hdu.trans hda.symm
  have hrad : B (u 0) (mfderiv IR I (P ∘ u) 0 (1 : ℝ)) = B (u 0) du :=
    (congrArg (fun v : E ↦ B (u 0) v) hcomp).trans
      (pairing_mfderiv_left_translate_lieGroupExp B hB (u 0) du)
  change HasDerivAt (fun t ↦ B (u t) (u t)) (2 * B (u 0) (mfderiv IR I (P ∘ u) 0 (1 : ℝ))) 0
  rw [hrad]
  let b : LinearMap.BilinForm ℝ E := B
  let C := b.toContinuousBilinearMap
  have hc := C.hasFDerivAt.comp_hasDerivAt 0 hu
  have henergy : HasDerivAt (fun t ↦ B (u t) (u t)) (B du (u 0) + B (u 0) du) 0 :=
    hc.clm_apply hu
  rwa [hs.eq du (u 0), ← two_mul] at henergy

set_option backward.isDefEq.respectTransparency false in
/-- The derivative of the quadratic energy of a local logarithm is
determined by the left-translated tangent of the group curve.

Blueprint: unitary_shimura.logarithmic_energy_variation
-/
theorem hasDerivAt_local_logarithmic_energy
    (B : LinearMap.BilinForm ℝ 𝔤) (hs : B.IsSymm)
    (hB : ∀ g : G, ∀ X Y : 𝔤,
      B (LieGroups.lieAdjoint (I := I) g X) (LieGroups.lieAdjoint (I := I) g Y) = B X Y)
    (Φ : PartialDiffeomorph IE I E G ∞)
    (hΦ : Set.EqOn (fun X : E ↦ lieGroupExp (I := I) (G := G) X) Φ Φ.source)
    (p : ℝ → G) (hp : MDifferentiableAt IR I p 0)
    (X : E) (hX : X ∈ Φ.source) (hp0 : p 0 = Φ X) :
    HasDerivAt (fun t ↦ B (Φ.symm (p t)) (Φ.symm (p t)))
      (2 * B X (mfderiv IR I (fun t ↦ (p 0)⁻¹ * p t) 0 (1 : ℝ))) 0 := by
  let u : ℝ → E := Φ.symm ∘ p
  have ht : p 0 ∈ Φ.target := hp0.symm ▸ Φ.map_source hX
  have hφd : MDifferentiableAt I IE Φ.symm (p 0) := Φ.symm.mdifferentiableAt (by simp) ht
  have hud : DifferentiableAt ℝ u 0 := (hφd.comp 0 hp).differentiableAt
  have hu0 : u 0 = X := by
    change Φ.symm (p 0) = X
    rw [hp0]
    exact Φ.left_inv hX
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), p t ∈ Φ.target :=
    hp.continuousAt (Φ.open_target.mem_nhds ht)
  have he : (fun t : ℝ ↦ lieGroupExp (I := I) (-(u 0 : 𝔤)) * lieGroupExp (I := I) (u t))
      =ᶠ[𝓝 0] (fun t : ℝ ↦ (p 0)⁻¹ * p t) := by
    filter_upwards [hnear] with t ht'
    have hu : u t ∈ Φ.source := Φ.map_target ht'
    have hx : lieGroupExp (I := I) (G := G) X = Φ X := hΦ hX
    have hut : lieGroupExp (I := I) (G := G) (u t) = Φ (u t) := hΦ hu
    rw [hu0, lieGroupExp_neg, hx, ← hp0, hut]
    exact congrArg ((p 0)⁻¹ * ·) (Φ.right_inv ht')
  have h := hasDerivAt_logarithmic_energy B hs hB u (deriv u 0) hud.hasDerivAt
  rw [he.mfderiv_eq, hu0] at h
  exact h

end

section

open scoped ContDiff Manifold Pointwise Topology
open Filter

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

end

open scoped ContDiff Manifold Topology
open Metric Set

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

end Langlands.RealCoveringGroups

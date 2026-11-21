import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringFiniteCartanProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCoveringSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCoverProductFactors
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup

/-! # Inducing and compact subgroups on a connected Levi factor -/

noncomputable section

open Topology
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

/-- The image in the factor group of the kernel of the Borel Cartan
retraction is homeomorphic to the original kernel and lies in the Borel.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem inducing_retraction_kernel_image_topology
    {G M : Type*} [Group G] [TopologicalSpace G] [Group M]
    (B : Subgroup G) (m : B →* M)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker] :
    let U := m.ker.map B.subtype
    SimplyConnectedSpace U ∧ LocallyPathConnectedSpace U ∧ U ≤ B := by
  intro U
  let i := B.subtype.comp m.ker.subtype
  have hi : IsEmbedding i := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hU : Set.range i = (U : Set G) := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(u : B), u.property, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, rfl⟩
  let e : m.ker ≃ₜ U := hi.toHomeomorph.trans (Homeomorph.setCongr hU)
  exact ⟨e.symm.toHomotopyEquiv.simplyConnectedSpace,
    e.symm.isOpenEmbedding.locallyPathConnectedSpace, Subgroup.map_subtype_le m.ker⟩

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the original positive–compact factorization to the
identity component uses precisely the original positive kernel image.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem connectedFactor_positive_factorization_of_original_retraction
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (B K : Subgroup H) (m : B →* ↥(B ⊓ K))
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (b : H → B) (k : H → K)
    (h : ∀ x, (b x : H) * (k x : H) = x ∧ m (b x) = 1) :
    let T := Subgroup.connectedComponentOfOne H
    let U := m.ker.map B.subtype
    let U₀ := U.comap T.subtype
    let D := B.comap T.subtype
    let C := K.comap T.subtype
    SimplyConnectedSpace U₀ ∧ LocallyPathConnectedSpace U₀ ∧ U₀.map T.subtype = U ∧ U₀ ≤ D ∧
      ∀ x : T, ∃ u : U₀, ∃ v : C, (u : T) * (v : T) = x := by
  intro T U U₀ D C
  obtain ⟨hU, hpath, hUB⟩ := inducing_retraction_kernel_image_topology B m
  let : SimplyConnectedSpace U := hU
  let : LocallyPathConnectedSpace U := hpath
  have hUT : U ≤ T := by
    intro x hx
    have hmem : (⟨x, hx⟩ : U) ∈ connectedComponent (1 : U) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ _
    have hcont : Continuous (U.subtype : U → H) := continuous_subtype_val
    have hval : U.subtype ⟨x, hx⟩ = x := rfl
    have hpoint := hcont.mapsTo_connectedComponent (1 : U) hmem
    rw [map_one, hval] at hpoint
    change x ∈ connectedComponent (1 : H)
    exact hpoint
  let e : U₀ ≃ₜ* U := Subgroup.subgroupOfContinuousMulEquivOfLe hUT
  have hmap : U₀.map T.subtype = U := by
    apply Subgroup.map_comap_eq_self
    intro x hx
    exact ⟨⟨x, hUT hx⟩, rfl⟩
  refine ⟨e.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace,
    e.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace, hmap,
    Subgroup.comap_mono hUB, ?_⟩
  intro x
  obtain ⟨hprod, hb⟩ := h (x : H)
  have hbU : (b (x : H) : H) ∈ U := ⟨b (x : H), hb, rfl⟩
  have hkT : (k (x : H) : H) ∈ T := by
    have heq : (k (x : H) : H) = (b (x : H) : H)⁻¹ * (x : H) := by
      calc
        _ = (b (x : H) : H)⁻¹ * ((b (x : H) : H) * (k (x : H) : H)) :=
          (inv_mul_cancel_left _ _).symm
        _ = _ := congrArg (fun y : H ↦ (b (x : H) : H)⁻¹ * y) hprod
    rw [heq]
    exact T.mul_mem (T.inv_mem (hUT hbU)) x.property
  exact ⟨⟨⟨b (x : H), hUT hbU⟩, hbU⟩, ⟨⟨k (x : H), hkT⟩, (k (x : H)).property⟩,
    Subtype.ext hprod⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- On the actual inverse-image Borel, the Cartan retraction has target
the actual intersection with the inverse-image compact subgroup. Its
kernel is homeomorphic to the base retraction kernel, and the two
retractions commute with projection to the base compact Cartan.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_leviFactor_inducing_retraction_of_covering
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (p : E →* G) (hp : IsCoveringMap (p : E → G)) (B K : Subgroup G)
    (m : B →* ↥(B ⊓ K)) (hm : Continuous m)
    (hret : ∀ z : ↥(B ⊓ K), m (Subgroup.inclusion inf_le_left z) = z)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker] :
    let B' := B.comap p
    let K' := K.comap p
    let pB := p.subgroupComap B
    let pM : ↥(B' ⊓ K') →* ↥(B ⊓ K) := p.subgroupComap (B ⊓ K)
    ∃ m' : B' →* ↥(B' ⊓ K'),
      Continuous m' ∧
      (∀ z : ↥(B' ⊓ K'), m' (Subgroup.inclusion inf_le_left z) = z) ∧
      pM.comp m' = m.comp pB ∧ SimplyConnectedSpace m'.ker ∧ LocallyPathConnectedSpace m'.ker := by
  intro B' K' pB pM
  let M := B ⊓ K
  let e : M.subgroupOf B ≃ₜ* M := Subgroup.subgroupOfContinuousMulEquivOfLe inf_le_left
  let r : B →* M.subgroupOf B := e.symm.toMonoidHom.comp m
  have hr : Continuous r := e.symm.continuous.comp hm
  have hret' (x : M.subgroupOf B) : r x = x := by
    change e.symm (m (x : B)) = x
    apply e.injective
    rw [e.apply_symm_apply]
    exact hret (e x)
  have hker : r.ker = m.ker := MonoidHom.ker_comp_of_injective m e.symm.toMonoidHom e.symm.injective
  let : SimplyConnectedSpace r.ker := hker.symm ▸ ‹SimplyConnectedSpace m.ker›
  let : LocallyPathConnectedSpace r.ker := hker.symm ▸ ‹LocallyPathConnectedSpace m.ker›
  have hpB : IsCoveringMap (pB : B' → B) := hp.restrictPreimage (B : Set G)
  obtain ⟨s, R, hs, hsproj, hR, hRproj, hRret, hRker, _⟩ :=
    exists_covering_finiteCartan_projection pB hpB (M.subgroupOf B) r hr hret'
  let N := B' ⊓ K'
  let e' : ((M.subgroupOf B).comap pB) ≃ₜ* N :=
    Subgroup.subgroupOfContinuousMulEquivOfLe (H := N) (K := B') inf_le_left
  let m' : B' →* N := e'.toMonoidHom.comp R
  have hm' : Continuous m' := e'.continuous.comp hR
  have hm'ret (x : N) : m' (Subgroup.inclusion inf_le_left x) = x := by
    change e' (R ((e'.symm x : (M.subgroupOf B).comap pB) : B')) = x
    rw [hRret, e'.apply_symm_apply]
  have hcomm : pM.comp m' = m.comp pB := by
    apply MonoidHom.ext
    intro x
    have h := congrArg (fun y : M.subgroupOf B ↦ e y) (hRproj x)
    change pM (m' x) = e (r (pB x)) at h
    change pM (m' x) = m (pB x)
    exact h.trans (e.apply_symm_apply (m (pB x)))
  have hm'ker : m'.ker = s.range :=
    (MonoidHom.ker_comp_of_injective R e'.toMonoidHom e'.injective).trans hRker
  have hcomp : (pB : B' → B) ∘ (s : r.ker → B') = Subtype.val := funext hsproj
  have hse : IsEmbedding s :=
    IsEmbedding.of_comp hs hpB.continuous (hcomp.symm ▸ IsEmbedding.subtypeVal)
  let es : r.ker ≃ₜ s.range := hse.toHomeomorph
  let ek : r.ker ≃ₜ m'.ker := es.trans (Homeomorph.setCongr
    (congrArg (fun W : Subgroup B' ↦ (W : Set B')) hm'ker.symm))
  exact ⟨m', hm', hm'ret, hcomm, ek.symm.toHomotopyEquiv.simplyConnectedSpace,
    ek.symm.isOpenEmbedding.locallyPathConnectedSpace⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The inverse-image inducing and compact subgroups on the same factor
projection have their pulled-back Lie structures. The smooth
factorization, compactness, and Cartan retraction hold on these
subgroups with the original projections.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_leviFactor_inducing_data_of_covering
    {G E F J T : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace F G]
    [LieGroup 𝓘(ℝ, F) ∞ G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (p : E →* G) (hp : IsCoveringMap (p : E → G)) (hsurj : Function.Surjective p) [Finite p.ker]
    (B K : Subgroup G) [ChartedSpace J B] [ChartedSpace T K]
    [LieGroup 𝓘(ℝ, J) ∞ B] [LieGroup 𝓘(ℝ, T) ∞ K]
    [CompactSpace K] [DiscreteTopology ↥(B ⊓ K)]
    (m : B →* ↥(B ⊓ K)) (hm : Continuous m)
    (hret : ∀ z : ↥(B ⊓ K), m (Subgroup.inclusion inf_le_left z) = z)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (b : G → B) (k : G → K)
    (hb : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, J) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, T) ∞ k)
    (hBK : ∀ x, (b x : G) * (k x : G) = x ∧ m (b x) = 1) :
    let B' := B.comap p
    let K' := K.comap p
    let hB := (hp.restrictPreimage (B : Set G)).isLocalHomeomorph
    let hK := (hp.restrictPreimage (K : Set G)).isLocalHomeomorph
    letI : ChartedSpace F E := localHomeomorphPullbackChartedSpace (V := F) hp.isLocalHomeomorph
    letI : ChartedSpace J B' := localHomeomorphPullbackChartedSpace (V := J) hB
    letI : ChartedSpace T K' := localHomeomorphPullbackChartedSpace (V := T) hK
    let pM : ↥(B' ⊓ K') →* ↥(B ⊓ K) := p.subgroupComap (B ⊓ K)
    LieGroup 𝓘(ℝ, F) ∞ E ∧ LieGroup 𝓘(ℝ, J) ∞ B' ∧ LieGroup 𝓘(ℝ, T) ∞ K' ∧
    CompactSpace K' ∧ DiscreteTopology ↥(B' ⊓ K') ∧
    ∃ (m' : B' →* ↥(B' ⊓ K')) (b' : E → B') (k' : E → K'),
      Continuous m' ∧
      (∀ z : ↥(B' ⊓ K'), m' (Subgroup.inclusion inf_le_left z) = z) ∧
      pM.comp m' = m.comp (p.subgroupComap B) ∧
      SimplyConnectedSpace m'.ker ∧ LocallyPathConnectedSpace m'.ker ∧
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, J) ∞ b' ∧ ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, T) ∞ k' ∧
      (∀ x, (b' x : E) * (k' x : E) = x) := by
  intro B' K' hB hK pM
  let : ChartedSpace F E := localHomeomorphPullbackChartedSpace (V := F) hp.isLocalHomeomorph
  let : ChartedSpace J B' := localHomeomorphPullbackChartedSpace (V := J) hB
  let : ChartedSpace T K' := localHomeomorphPullbackChartedSpace (V := T) hK
  have hpD : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ p :=
    localHomeomorphPullback_isLocalDiffeomorph (V := F) hp.isLocalHomeomorph
  have hBD : IsLocalDiffeomorph 𝓘(ℝ, J) 𝓘(ℝ, J) ∞ (p.subgroupComap B) :=
    localHomeomorphPullback_isLocalDiffeomorph (V := J) hB
  have hKD : IsLocalDiffeomorph 𝓘(ℝ, T) 𝓘(ℝ, T) ∞ (p.subgroupComap K) :=
    localHomeomorphPullback_isLocalDiffeomorph (V := T) hK
  have hM : IsCoveringMap (pM : ↥(B' ⊓ K') → ↥(B ⊓ K)) :=
    hp.restrictPreimage ((B ⊓ K : Subgroup G) : Set G)
  let U := m.ker.map B.subtype
  obtain ⟨hU, hUl, _⟩ := inducing_retraction_kernel_image_topology B m
  let : SimplyConnectedSpace U := hU
  let : LocallyPathConnectedSpace U := hUl
  have hbU (x : G) : (b x : G) ∈ U := ⟨b x, (hBK x).2, rfl⟩
  obtain ⟨b', k', hb', hk', hf'⟩ := exists_smooth_product_factors_of_simplyConnected_positive
    p hp hpD.contMDiff B K U hBD hKD b k (fun x ↦ (hBK x).1) hb hk hbU
  obtain ⟨m', hm', hr', hc', hs', hl'⟩ :=
    exists_leviFactor_inducing_retraction_of_covering p hp B K m hm hret
  exact ⟨localHomeomorphPullback_lieGroup (V := F) p hp.isLocalHomeomorph,
    localHomeomorphPullback_lieGroup (V := J) (p.subgroupComap B) hB,
    localHomeomorphPullback_lieGroup (V := T) (p.subgroupComap K) hK,
    compactSpace_comap_of_covering_finite_ker p hsurj hp K, hM.isLocalHomeomorph.comap_discreteTopology,
    m', b', k', hm', hr', hc', hs', hl', hb', hk', hf'⟩

end Langlands.RealCoveringGroups

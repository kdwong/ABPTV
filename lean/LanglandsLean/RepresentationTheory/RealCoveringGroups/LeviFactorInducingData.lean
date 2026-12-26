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

/-- The image of the connected kernel in the ambient group is connected.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem inducing_retraction_kernel_image_connected
    {G M : Type*} [Group G] [TopologicalSpace G] [Group M]
    (B : Subgroup G) (m : B →* M) [ConnectedSpace m.ker] :
    ConnectedSpace (m.ker.map B.subtype) := by
  apply isConnected_iff_connectedSpace.mp
  rw [Subgroup.coe_map, Set.image_eq_range]
  exact isConnected_range (continuous_subtype_val.comp continuous_subtype_val)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- The Cartan retraction on the inverse-image Borel commutes with the
original retraction. Its kernel is identified with the original positive
kernel by the continuous section of the restricted covering.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_leviFactor_inducing_retraction_and_section_of_covering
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
      pM.comp m' = m.comp pB ∧ SimplyConnectedSpace m'.ker ∧ LocallyPathConnectedSpace m'.ker ∧
      ∃ s : m.ker →* B', Continuous s ∧ ∀ u, pB (s u) = (u : B) := by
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
  let i := Subgroup.inclusion hker.ge
  exact ⟨m', hm', hm'ret, hcomm, ek.symm.toHomotopyEquiv.simplyConnectedSpace,
    ek.symm.isOpenEmbedding.locallyPathConnectedSpace, s.comp i,
    hs.comp (continuous_subtype_val.subtype_mk _), fun u ↦ hsproj (i u)⟩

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
  obtain ⟨m', hm', hr', hc', hs', hl', s, hs, hproj⟩ :=
    exists_leviFactor_inducing_retraction_and_section_of_covering p hp B K m hm hret
  let u (x : E) : m.ker := ⟨b (p x), (hBK (p x)).2⟩
  let ℓ (x : E) : E := s (u x)
  have hℓ : Continuous ℓ := continuous_subtype_val.comp
    (hs.comp ((hb.continuous.comp hp.continuous).subtype_mk _))
  have hℓp (x : E) : p (ℓ x) = (b (p x) : G) :=
    congrArg (fun y : B ↦ (y : G)) (hproj (u x))
  obtain ⟨b', k', hb', hk', hf'⟩ := exists_smooth_product_factors_of_lift
    p B K hpD.contMDiff hBD hKD b k (fun x ↦ (hBK x).1) hb hk ℓ hℓ hℓp
  exact ⟨localHomeomorphPullback_lieGroup (V := F) p hp.isLocalHomeomorph,
    localHomeomorphPullback_lieGroup (V := J) (p.subgroupComap B) hB,
    localHomeomorphPullback_lieGroup (V := T) (p.subgroupComap K) hK,
    compactSpace_comap_of_covering_finite_ker p hsurj hp K, hM.isLocalHomeomorph.comap_discreteTopology,
    m', b', k', hm', hr', hc', hs', hl', hb', hk', hf'⟩

end Langlands.RealCoveringGroups

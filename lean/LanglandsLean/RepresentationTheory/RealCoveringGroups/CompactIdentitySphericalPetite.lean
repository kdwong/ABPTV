import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteCompactImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComponentSphericalPetite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactIdentityImageAtlas
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-! # Spherical petite multiplicities from the compact identity component -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace

variable {G V ι Rts U W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype Rts] [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup W] [Module ℝ W]
  (P : RootPairing Rts ℝ U W) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  (A K C : Subgroup G) [ChartedSpace V K] [LieGroup 𝓘(ℝ, V) ∞ K] [CompactSpace K]
  [Finite ↥(A ⊓ K)]

local notation "K₀" => Subgroup.connectedComponentOfOne K
local notation "B" => A.comap C.subtype

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4400000 in
/-- The spherical petite assertions on a compact identity component
realized in a subgroup of the ambient group give the assertions for
the full compact group. The quotient isomorphism is induced by the
inclusions and preserves the ambient values of representatives.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem exists_sphericalPetite_full_of_compact_identity_image :
    let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, V) ∞
    ∀ (j : K₀ →* C) (_hj : ∀ k : K₀, (j k).val = k.val.val)
    [ChartedSpace V j.range] [LieGroup 𝓘(ℝ, V) ∞ j.range] [CompactSpace j.range],
    ∀
    (_hn : Subgroup.normalizer (B : Set C) = (Subgroup.normalizer (A : Set G)).comap C.subtype)
    (_hmeet : ∀ x : G, ∃ m : ↥(A ⊓ K), (m : G) ∈ connectedComponent x)
    (_hcomponent : ∀ k : K, (k : G) ∈ connectedComponent (1 : G) ↔
      k ∈ connectedComponent (1 : K))
    (rot : ι → ℝ → K) (_hrot : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ (rot i))
    (hrot₀ : ∀ i, rot i 0 = 1)
    (_hconj : ∀ (m : ↥(A ⊓ K)) i,
      let g : K := ⟨m.val, m.property.2⟩
      (∀ t, g * rot i t * g⁻¹ = rot i t) ∨
      (∀ t, g * rot i t * g⁻¹ = rot i (-t)))
    (γ : ι → ℝ → j.range) (hγ₀ : ∀ i, γ i 0 = 1)
    (_hγ : ∀ i t, (γ i t).val.val = (rot i t).val),
    let L := j.range
    let N := L ⊓ Subgroup.normalizer (B : Set C)
    let N' := K ⊓ Subgroup.normalizer (A : Set G)
    let ZL := fun i ↦ rootCompactGenerator (I := 𝓘(ℝ, V)) (γ i) (hγ₀ i)
    let ZK := fun i ↦ rootCompactGenerator (I := 𝓘(ℝ, V)) (rot i) (hrot₀ i)
    ∀ w : N ⧸ Subgroup.subgroupOf B N ≃* P.weylGroup,
      SphericalPetiteClassification P b B L ZL w →
      ∃ q : N ⧸ Subgroup.subgroupOf B N ≃* N' ⧸ A.subgroupOf N',
        (∀ (x : N) (y : N'), x.val.val = y.val → q (QuotientGroup.mk x) = QuotientGroup.mk y) ∧
        SphericalPetiteClassification P b A K ZK (q.symm.trans w) := by
  intro _ j hj _ _ _ hn hmeet hcomponent rot hrot hrot₀ hconj γ hγ₀ hγ L N N' ZL ZK w hclass
  let : LocallyConnectedSpace K := ChartedSpace.locallyConnectedSpace V K
  let H := L.map C.subtype
  have hH : Subgroup.map K.subtype K₀ = H := by
    ext x
    constructor
    · rintro ⟨k, hk, hkv⟩
      refine ⟨j ⟨k, hk⟩, ⟨⟨k, hk⟩, rfl⟩, ?_⟩
      exact (hj ⟨k, hk⟩).trans hkv
    · rintro ⟨l, ⟨k, rfl⟩, hk⟩
      exact ⟨k.val, k.property, (hj k).symm.trans hk⟩
  have hAtlas := exists_compactIdentityImage_atlas (I := 𝓘(ℝ, V)) K
  have hprod := compactCartan_mul_identityComponent_of_meets_components A K hmeet hcomponent
  dsimp only at hAtlas
  rw [hH] at hAtlas hprod
  obtain ⟨hHK, hopen, hS, hnormal, hcompact, s, hLie, hinc, hs, _⟩ := hAtlas
  let S := H.subgroupOf K
  let : Fact (IsOpen (S : Set K)) := ⟨hopen⟩
  let : S.Normal := hnormal
  let := hcompact
  let := s
  let := hLie
  let : Finite ↥(A ⊓ H) := Finite.of_injective (Subgroup.inclusion (inf_le_inf_left _ hHK))
    (fun x y h ↦ Subtype.ext (congrArg (fun z : ↥(A ⊓ K) ↦ z.val) h))
  let e := L.equivMapOfInjective C.subtype Subtype.val_injective
  have he : Continuous e := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let eh := e.toEquiv.toHomeomorphOfContinuousClosed he he.isClosedMap
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  have he₁ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ e :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e he
  have he₂ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ e.symm :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.symm eh.symm.continuous
  have hmem (i : ι) (t : ℝ) : rot i t ∈ S := by
    change rot i t ∈ H.subgroupOf K
    rw [hS]
    change rot i t ∈ connectedComponent (1 : K)
    have ht : t ∈ connectedComponent (0 : ℝ) := by simp [PreconnectedSpace.connectedComponent_eq_univ]
    simpa only [hrot₀ i] using
      (hrot i).continuous.mapsTo_connectedComponent (0 : ℝ) ht
  let η (i : ι) (t : ℝ) : S := ⟨rot i t, hmem i t⟩
  have hη₀ (i : ι) : η i 0 = 1 := Subtype.ext (hrot₀ i)
  let O : TopologicalSpace.Opens K := ⟨S, hopen⟩
  have hη (i : ι) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ (η i) :=
    (ContMDiff.subtypeVal_comp_iff O _).mp (hrot i)
  let p := Subgroup.subgroupOfEquivOfLe hHK
  let β (i : ι) (t : ℝ) : H := p (η i t)
  have hβ₀ (i : ι) : β i 0 = 1 := by simp [β, hη₀]
  have hβ (i : ι) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ (β i) := hs.comp (hη i)
  have hmatch (i : ι) (t : ℝ) : e (γ i t) = β i t := Subtype.ext (hγ i t)
  have hγs (i : ι) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ (γ i) := by
    refine (he₂.comp (hβ i)).congr fun t ↦ ?_
    exact (e.symm_apply_apply (γ i t)).symm.trans (congrArg e.symm (hmatch i t))
  obtain ⟨q, hq, htransfer⟩ :=
    sphericalPetite_iff_and_individual_of_compact_image A L P b C.subtype
      Subtype.val_injective hn he₁ he₂ β γ hβ hγs hβ₀ hγ₀ hmatch
  let qK := compactComponentNormalizerQuotientEquiv A K H hHK hprod
  have hFull := sphericalPetite_iff_and_individual_of_compact_components P b A K H
    hHK hinc hs hprod η hη hη₀ hconj (q.symm.trans w) (htransfer w hclass)
  refine ⟨q.trans qK, fun x y hxy ↦ ?_, hFull⟩
  have hxN : x.val ∈ (Subgroup.normalizer (A : Set G)).comap C.subtype := hn ▸ x.property.2
  let yH : ↥(H ⊓ Subgroup.normalizer (A : Set G)) :=
    ⟨x.val.val, ⟨x.val, x.property.1, rfl⟩, hxN⟩
  rw [MulEquiv.trans_apply, hq x yH rfl]
  change QuotientGroup.mk (⟨yH.val, hHK yH.property.1, yH.property.2⟩ : N') = QuotientGroup.mk y
  exact congrArg QuotientGroup.mk (Subtype.ext hxy)

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerQuotientImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCentralQuotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteMultiplicityTransfer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComponentSphericalPetite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactIdentityImageAtlas

/-! # Spherical petite multiplicities from the compact identity component -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open Representation

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- When the normalizer of the inverse image is the inverse image of
the normalizer, the induced equivalence of normalizer quotients
identifies the whole spherical multiplicity of a representation of
the compact image with that of its pullback.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem exists_sphericalCompactMultiplicityEquiv_of_image
    {E G : Type*} [Group E] [Group G] (f : E →* G) (A : Subgroup G) (L : Subgroup E)
    (hn : Subgroup.normalizer (A.comap f : Set E) = (Subgroup.normalizer (A : Set G)).comap f) :
    let B := A.comap f
    let H := L.map f
    let N := L ⊓ Subgroup.normalizer (B : Set E)
    let N' := H ⊓ Subgroup.normalizer (A : Set G)
    ∃ q : N ⧸ B.subgroupOf N ≃* N' ⧸ A.subgroupOf N',
      (∀ (x : N) (y : N'), f x.val = y.val → q (QuotientGroup.mk x) = QuotientGroup.mk y) ∧
      ∀ (X : Type*) [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ H X),
        Nonempty (Representation.Equiv
          ((compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A H)).comp
            q.toMonoidHom)
          (compactMultiplicityRepresentation (μ := ρ.comp (f.subgroupMap L))
            (trivial_comp_cartan_inclusion B L))) := by
  intro B H N N'
  obtain ⟨q, hq⟩ := exists_normalizerQuotientEquiv_map_of_comap f A L hn
  have hn' (x : N) : f x.val ∈ N' := by
    refine ⟨⟨x.val, x.property.1, rfl⟩, ?_⟩
    exact show x.val ∈ (Subgroup.normalizer (A : Set G)).comap f from hn ▸ x.property.2
  let p : N →* N' := (f.comp N.subtype).codRestrict N' hn'
  let M := B ⊓ L
  let M' := A ⊓ H
  let m : M →* M' := (f.comp M.subtype).codRestrict M' (fun x ↦
    ⟨x.property.1, x.val, x.property.2, rfl⟩)
  have hm : Function.Surjective m := by
    intro y
    obtain ⟨x, hx, hxy⟩ := y.property.2
    have hxB : x ∈ B := by
      change f x ∈ A
      rw [hxy]
      exact y.property.1
    exact ⟨⟨x, hxB, hx⟩, Subtype.ext hxy⟩
  refine ⟨q, hq, fun X _ _ ρ ↦ ?_⟩
  exact ⟨(sphericalCompactMultiplicityEquiv_of_surjectiveCartan B L A H
    (f.subgroupMap L) m hm (fun _ ↦ rfl) p q.toMonoidHom (fun _ ↦ rfl)
    (fun x ↦ hq x (p x) rfl) ρ).symm⟩

end

section

open Representation
open scoped ContDiff Manifold

attribute [local instance 25] complexModuleReal complexModuleScalarTower

variable {G G' E X E' X' ι : Type*} [Group G] [Group G']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace X'] {J : ModelWithCorners ℝ E' X'}
  (A K : Subgroup G) (B L : Subgroup G')
  [TopologicalSpace K] [ChartedSpace X K] [LieGroup I ∞ K] [CompactSpace K]
  [TopologicalSpace L] [ChartedSpace X' L] [LieGroup J ∞ L] [CompactSpace L]

set_option quotPrecheck false in
local notation "tr[" D "," H "]" => Representation.trivial ℂ ↥(D ⊓ H) ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
private theorem sphericalPetite_pullback_of_cartan
    (p : L →* K) (hp : Function.Surjective p) (hs : ContMDiff J I ∞ p)
    (hm : ∀ x : ↥(B ⊓ L), ∃ y : ↥(A ⊓ K), p ⟨x.val, x.property.2⟩ = ⟨y.val, y.property.2⟩)
    (γ : ι → ℝ → K) (η : ι → ℝ → L)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (hη : ∀ i, ContMDiff 𝓘(ℝ, ℝ) J ∞ (η i))
    (γ₀ : ∀ i, γ i 0 = 1) (η₀ : ∀ i, η i 0 = 1)
    (he : ∀ i t, p (η i t) = γ i t)
    (τ : FDRep ℂ K) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
    (hi : Representation.IsIrreducible τ.ρ) :
    let Z := fun i ↦ rootCompactGenerator (I := I) (γ i) (γ₀ i)
    let Z' := fun i ↦ rootCompactGenerator (I := J) (η i) (η₀ i)
    let υ : FDRep ℂ L := FDRep.of (τ.ρ.comp p)
    let hυ : IsSmoothFiniteRepresentation (I := J) inferInstance υ.ρ := hτ.comp p hs
    let hir : Representation.IsIrreducible υ.ρ :=
      (irreducible_comp_surjective_iff p hp τ.ρ).mpr hi
    compactTypeMk τ hτ hi ∈ petiteCompactTypes A K Z tr[A, K] →
      compactTypeMk υ hυ hir ∈ petiteCompactTypes B L Z' tr[B, L] := by
  intro Z Z' υ hυ hir hpetite
  obtain ⟨hl, j, hj⟩ :=
    (compactTypeMk_mem_petiteCompactTypes_iff A K Z tr[A, K] τ hτ hi).mp hpetite
  have ht := (hasCompactTypeLevelAtMost_mk Z 2 τ hτ hi).mp hl
  have ht' := hasRepresentationLevelAtMost_comp_of_restricted_rotations inferInstance
    τ.ρ hτ p hs id γ η hγ hη γ₀ η₀ he 2 ht
  let j' : IntertwiningMap tr[B, L]
      (υ.ρ.comp (Subgroup.inclusion (inf_le_right : B ⊓ L ≤ L))) :=
    ⟨j.toLinearMap, fun x ↦ by
      obtain ⟨y, hy⟩ := hm x
      change LinearMap.comp j.toLinearMap 1 = (τ.ρ (p ⟨x.val, x.property.2⟩)).comp j.toLinearMap
      rw [hy]
      exact j.isIntertwining' y⟩
  exact (compactTypeMk_mem_petiteCompactTypes_iff B L Z' tr[B, L] υ hυ hir).mpr
    ⟨(hasCompactTypeLevelAtMost_mk Z' 2 υ hυ hir).mpr ht', j', hj⟩

variable {Rts U V : Type*} [Fintype Rts]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [AddCommGroup V] [Module ℝ V]
  (P : RootPairing Rts ℝ U V) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- A compact subgroup and its smooth isomorphic image have the same
two spherical petite assertions, with the quotient map on normalizer
representatives induced by the original homomorphism.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem sphericalPetite_iff_and_individual_of_compact_image
    (f : G' →* G) (hf : Function.Injective f)
    [TopologicalSpace ↥(L.map f)] [ChartedSpace X ↥(L.map f)]
    [LieGroup I ∞ ↥(L.map f)] [CompactSpace ↥(L.map f)]
    (hn : Subgroup.normalizer (A.comap f : Set G') = (Subgroup.normalizer (A : Set G)).comap f)
    (he : ContMDiff J I ∞ (L.equivMapOfInjective f hf))
    (hei : ContMDiff I J ∞ (L.equivMapOfInjective f hf).symm)
    (γ : ι → ℝ → ↥(L.map f)) (η : ι → ℝ → L)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (hη : ∀ i, ContMDiff 𝓘(ℝ, ℝ) J ∞ (η i))
    (γ₀ : ∀ i, γ i 0 = 1) (η₀ : ∀ i, η i 0 = 1)
    (hcurve : ∀ i t, L.equivMapOfInjective f hf (η i t) = γ i t) :
    let D := A.comap f
    let H := L.map f
    let N := L ⊓ Subgroup.normalizer (D : Set G')
    let N' := H ⊓ Subgroup.normalizer (A : Set G)
    let Z := fun i ↦ rootCompactGenerator (I := I) (γ i) (γ₀ i)
    let Z' := fun i ↦ rootCompactGenerator (I := J) (η i) (η₀ i)
    ∃ q : N ⧸ D.subgroupOf N ≃* N' ⧸ A.subgroupOf N',
      (∀ (x : N) (y : N'), f x.val = y.val → q (QuotientGroup.mk x) = QuotientGroup.mk y) ∧
      ∀ w : N ⧸ D.subgroupOf N ≃* P.weylGroup,
        SphericalPetiteClassification P b D L Z' w →
        SphericalPetiteClassification P b A H Z (q.symm.trans w) := by
  intro D H N N' Z Z'
  let e := L.equivMapOfInjective f hf
  obtain ⟨q, hq, hmult⟩ := exists_sphericalCompactMultiplicityEquiv_of_image f A L hn
  have hm (x : ↥(D ⊓ L)) : ∃ y : ↥(A ⊓ H),
      e ⟨x.val, x.property.2⟩ = ⟨y.val, y.property.2⟩ := by
    exact ⟨⟨f x.val, x.property.1, x.val, x.property.2, rfl⟩, rfl⟩
  have hmi (y : ↥(A ⊓ H)) : ∃ x : ↥(D ⊓ L),
      e.symm ⟨y.val, y.property.2⟩ = ⟨x.val, x.property.2⟩ := by
    obtain ⟨x, hx, heq⟩ := y.property.2
    have hxD : x ∈ D := by
      change f x ∈ A
      rw [heq]
      exact y.property.1
    refine ⟨⟨x, hxD, hx⟩, ?_⟩
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext heq.symm
  refine ⟨q, hq, fun w hclass ↦
    sphericalPetite_iff_and_individual_of_multiplicityEquivalences P b A H D L Z Z'
      q w hclass ?_ ?_⟩
  · intro τ hτ hi hp
    refine ⟨FDRep.of (τ.ρ.comp e.toMonoidHom), hτ.comp _ he,
      (irreducible_comp_surjective_iff e.toMonoidHom e.surjective τ.ρ).mpr hi, ?_,
      hmult τ τ.ρ⟩
    exact sphericalPetite_pullback_of_cartan A H D L e.toMonoidHom e.surjective he
      hm γ η hγ hη γ₀ η₀ hcurve τ hτ hi hp
  · intro υ hυ hi hp
    let τ : FDRep ℂ H := FDRep.of (υ.ρ.comp e.symm.toMonoidHom)
    have hecurve (i : ι) (t : ℝ) : e.symm (γ i t) = η i t := by
      rw [← hcurve, e.symm_apply_apply]
    obtain ⟨s⟩ := hmult υ τ.ρ
    have heρ : τ.ρ.comp (f.subgroupMap L) = υ.ρ := by
      apply MonoidHom.ext
      intro x
      change υ.ρ (e.symm (e x)) = υ.ρ x
      rw [e.symm_apply_apply]
    refine ⟨τ, hυ.comp _ hei,
      (irreducible_comp_surjective_iff e.symm.toMonoidHom e.symm.surjective υ.ρ).mpr hi, ?_,
      ⟨heρ ▸ s⟩⟩
    exact sphericalPetite_pullback_of_cartan D L A H e.symm.toMonoidHom e.symm.surjective hei
      hmi η γ hη hγ η₀ γ₀ hecurve υ hυ hi hp

end

open scoped ContDiff Manifold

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

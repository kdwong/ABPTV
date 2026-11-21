import TauCeti.Geometry.Lie.AutomaticSmoothness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringInducingProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCoverProductFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCoveringSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactRestrictionAlong

/-!
# Distinguished constituents for finite Cartan inducing types

The finite Cartan type may be any finite-dimensional irreducible complex
representation, including a genuine type on the original covering Cartan.
The compact extension remains supplied. The original smooth factors and
Cartan retraction give multiplicity one and the distinguished subquotient
for the actual differentiated normalized principal series.

`Multiplicative A` denotes the additive split logarithm written as a group
homomorphism. No finite generation, finite length or classification at a
fixed infinitesimal character is asserted.

Home node: `unitary_shimura.original_distinguished_principal_series`.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] principalSeriesLieGroup

private theorem isIrreducible_comp_surjective
    {D H V : Type*} [Group D] [Group H] [AddCommGroup V] [Module ℂ V]
    (δ : Representation ℂ D V) [Representation.IsIrreducible δ]
    (p : H →* D) (hp : Function.Surjective p) :
    Representation.IsIrreducible (δ.comp p) := by
  let e : Subrepresentation (δ.comp p) ≃o Subrepresentation δ :=
    { toFun := fun S ↦
        { toSubmodule := S.toSubmodule
          apply_mem_toSubmodule := fun g v hv ↦ by
            obtain ⟨x, rfl⟩ := hp g
            exact S.apply_mem_toSubmodule x hv }
      invFun := fun S ↦
        { toSubmodule := S.toSubmodule
          apply_mem_toSubmodule := fun g _ hv ↦ S.apply_mem_toSubmodule (p g) hv }
      left_inv := fun S ↦ by ext v; rfl
      right_inv := fun S ↦ by ext v; rfl
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder_iff.mpr inferInstance

/-- The Cartan retraction on the Borel and the inclusion of its compact
intersection give the same inducing action on that intersection. The
restriction of the compact extension there is irreducible.

Blueprint: unitary_shimura.original_distinguished_principal_series
-/
theorem cartan_retraction_compact_intersection
    {G A W : Type*} [Group G] [AddCommGroup A] [AddCommGroup W] [Module ℂ W]
    (B K M : Subgroup G) (hM : M = B ⊓ K)
    (m : B →* M) (logA : B →* Multiplicative A)
    (hret : ∀ x : M, m (Subgroup.inclusion (hM.le.trans inf_le_left) x) = x)
    (hlogM : logA.comp (Subgroup.inclusion (hM.le.trans inf_le_left)) = 1)
    (δ : Representation ℂ M W) [Representation.IsIrreducible δ]
    (μ : Representation ℂ K W)
    (hres : μ.comp (Subgroup.inclusion (hM.le.trans inf_le_right)) = δ) :
    logA.comp (K.subtype.subgroupComap B) = 1 ∧
      δ.comp (m.comp (K.subtype.subgroupComap B)) = μ.comp (B.comap K.subtype).subtype ∧
      Representation.IsIrreducible (μ.comp (B.comap K.subtype).subtype) := by
  let C := B.comap K.subtype
  let j : C →* B := K.subtype.subgroupComap B
  let iC : C →* M := (K.subtype.comp C.subtype).codRestrict M (fun x ↦ by
    rw [hM]
    exact ⟨x.property, x.val.property⟩)
  have hiC : Function.Surjective iC := by
    intro x
    exact ⟨⟨⟨x, (hM.le.trans inf_le_right) x.property⟩,
      (hM.le.trans inf_le_left) x.property⟩, rfl⟩
  have hmj : m.comp j = iC := MonoidHom.ext fun x ↦ hret (iC x)
  have hlogj : logA.comp j = 1 := MonoidHom.ext fun x ↦ DFunLike.congr_fun hlogM (iC x)
  have hμC : μ.comp C.subtype = δ.comp iC := by
    ext x v
    exact DFunLike.congr_fun (DFunLike.congr_fun hres (iC x)) v
  change logA.comp j = 1 ∧ δ.comp (m.comp j) = μ.comp C.subtype ∧
    Representation.IsIrreducible (μ.comp C.subtype)
  rw [hmj, hμC]
  exact ⟨hlogj, rfl, isIrreducible_comp_surjective δ iC hiC⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- An arbitrary irreducible finite Cartan type has multiplicity one and a
unique distinguished simple subquotient when it extends smoothly to the
compact subgroup. The original Cartan retraction and vanishing of the
split logarithm on the Cartan derive the compact inducing comparison.

Blueprint: unitary_shimura.original_distinguished_principal_series
-/
theorem normalizedPrincipalSeries_properties_of_cartan_retraction
    {EG EB EK G A W : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (B K M : Subgroup G) [Finite M] [CompactSpace K] (hM : M = B ⊓ K)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (hret : ∀ x : M, m (Subgroup.inclusion (hM.le.trans inf_le_left) x) = x)
    (hlogM : logA.comp (Subgroup.inclusion (hM.le.trans inf_le_left)) = 1)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (δ : Representation ℂ M W) [Representation.IsIrreducible δ]
    (μ : Representation ℂ K W)
    (hμ : ∀ v : W, ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, W) ∞ (fun x : K ↦ μ x v))
    (hres : μ.comp (Subgroup.inclusion (hM.le.trans inf_le_right)) = δ)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ positiveRoots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    IsSmoothLocallyFinite (I := 𝓘(ℝ, EK)) P.toRepresentation ∧
      IsAdmissible (I := 𝓘(ℝ, EK)) P.toRepresentation ∧
      Module.finrank ℂ (Representation.IntertwiningMap μ P.toRepresentation) = 1 ∧
      HasDistinguishedJointTypeSubquotient μ P.toRepresentation
        (normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA δ positiveRoots ν) := by
  dsimp only
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, EG) ∞
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, EK) ∞
  let : DiscreteTopology M := Finite.instDiscreteTopology
  let σ := normalizedInducingRepresentation m logA δ positiveRoots ν
  let C := B.comap K.subtype
  let j : C →* B := K.subtype.subgroupComap B
  obtain ⟨hlogj, hδC, hμC⟩ := cartan_retraction_compact_intersection
    B K M hM m logA hret hlogM δ μ hres
  let : Representation.IsIrreducible (μ.comp C.subtype) := hμC
  have hσres : σ.comp j = μ.comp C.subtype :=
    (normalizedInducingRepresentation_comp m logA δ positiveRoots ν j hlogj).trans hδC
  have hi : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (K.subtype : K → G) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom K.subtype continuous_subtype_val
  have hσ (v : W) : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, W) ∞ (fun x : B ↦ σ x v) :=
    contMDiff_normalizedInducingRepresentation 𝓘(ℝ, EB)
      m logA δ positiveRoots ν hm hlog v
  refine ⟨isSmoothLocallyFinite_smoothFiniteCoinduced 𝓘(ℝ, EG) 𝓘(ℝ, EK)
    K.subtype B.subtype σ hi,
    isAdmissible_normalizedPrincipalSeries 𝓘(ℝ, EG) B K 𝓘(ℝ, EK)
      m logA δ positiveRoots ν (fun g ↦ ⟨b g, k g, hBK g⟩),
    finrank_intertwiningMap_smoothFiniteCoinduced 𝓘(ℝ, EG) B K 𝓘(ℝ, EB) 𝓘(ℝ, EK)
      σ hi b k hBK hb hk hσ μ hμ hσres, ?_⟩
  exact exists_distinguished_smoothFiniteCoinduced 𝓘(ℝ, EG) B K 𝓘(ℝ, EB) 𝓘(ℝ, EK)
    σ hi b k hBK hb hk hσ μ hμ hσres
    (normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA δ positiveRoots ν)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The compact type of the normalized series has a prescribed orbit
on the compact subgroup, with identity evaluation on the coefficient.

Blueprint: unitary_shimura.original_distinguished_principal_series
-/
theorem exists_normalizedPrincipalSeries_compactOrbit_of_cartan_retraction
    {EG EB EK G A W : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (B K M : Subgroup G) [Finite M] (hM : M = B ⊓ K)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (hret : ∀ x : M, m (Subgroup.inclusion (hM.le.trans inf_le_left) x) = x)
    (hlogM : logA.comp (Subgroup.inclusion (hM.le.trans inf_le_left)) = 1)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (δ : Representation ℂ M W) [Representation.IsIrreducible δ]
    (μ : Representation ℂ K W)
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) inferInstance μ)
    (hres : μ.comp (Subgroup.inclusion (hM.le.trans inf_le_right)) = δ)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ positiveRoots ν
    ∃ F : Representation.IntertwiningMap μ P.toRepresentation,
      (∀ v (u : K), (F v).val.val (u : G) = μ u v) ∧ (∀ v, (F v).val.val 1 = v) := by
  intro P
  let : CompleteSpace EG := FiniteDimensional.complete ℝ EG
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, EG) ∞
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, EK) ∞
  let : DiscreteTopology M := Finite.instDiscreteTopology
  let C := B.comap K.subtype
  let j : C →* B := K.subtype.subgroupComap B
  let σ := normalizedInducingRepresentation m logA δ positiveRoots ν
  obtain ⟨hlogj, hδC, _⟩ := cartan_retraction_compact_intersection
    B K M hM m logA hret hlogM δ μ hres
  have hσres : σ.comp j = μ.comp C.subtype :=
    (normalizedInducingRepresentation_comp m logA δ positiveRoots ν j hlogj).trans hδC
  have hi : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (K.subtype : K → G) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom K.subtype continuous_subtype_val
  have hσ (v : W) : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, W) ∞ (fun x : B ↦ σ x v) :=
    contMDiff_normalizedInducingRepresentation 𝓘(ℝ, EB)
      m logA δ positiveRoots ν hm hlog v
  have hC (x : B) (u : K) (hx : (x : G) = (u : G)) : ∃ c : C, j c = x ∧ c.val = u :=
    ⟨⟨u, show (u : G) ∈ B from hx ▸ x.property⟩, Subtype.ext hx.symm, rfl⟩
  obtain ⟨e, he⟩ := exists_equiv_smoothCompactRestrictionAlong
    B.subtype K.subtype C.subtype j σ (fun _ ↦ rfl) hC hi b k hBK hb hk
      (contMDiff_finiteRepresentation_action σ hσ)
  let c : Representation.IntertwiningMap (μ.comp C.subtype) (σ.comp j) :=
    ⟨LinearMap.id, fun x ↦ by rw [hσres, LinearMap.id_comp, LinearMap.comp_id]⟩
  refine exists_inducedCompactOrbit_of_restriction_equiv
    B.subtype K.subtype C.subtype j σ μ ?_ c e he
  let t := (Module.finBasis ℂ W).equivFun
  have ht := (isSmoothFiniteRepresentation_iff_contMDiff _ μ t).mp hμ
  let : Module ℝ W := Module.restrictScalars ℝ ℂ W
  let : IsScalarTower ℝ ℂ W := IsScalarTower.restrictScalars ℝ ℂ W
  exact (isSmoothFiniteRepresentation_iff_contMDiff _ μ t).mpr ht


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The original simply connected inducing kernel lifts the original smooth
Iwasawa factors to a double cover. The original finite Cartan retraction
lifts at the same time. Every irreducible inducing type admitting a smooth
compact extension then has multiplicity one and a distinguished simple
subquotient. In particular, the type need not descend through the cover.

Blueprint: unitary_shimura.original_distinguished_principal_series
-/
theorem exists_covering_distinguishedPrincipalSeries_of_cartan_factors
    {EG Ehat EB EK G Ghat A : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [CompleteSpace Ehat]
    [FiniteDimensional ℝ Ehat] [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat]
    [ChartedSpace Ehat Ghat] [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat]
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat)
    (hC : IsLieGroupDoubleCover (IE := 𝓘(ℝ, Ehat)) (IG := 𝓘(ℝ, EG)) C)
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B K M : Subgroup G) [Finite M] [CompactSpace K] (hM : M = B ⊓ K)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (hret : ∀ x : M, m (Subgroup.inclusion (hM.le.trans inf_le_left) x) = x)
    (hlogM : logA.comp (Subgroup.inclusion (hM.le.trans inf_le_left)) = 1)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k) (hbm : ∀ g, m (b g) = 1) :
    let cBhat := coverPreimageChartedSpace (V := EB) C B hC.1
    let cKhat := coverPreimageChartedSpace (V := EK) C K hC.1
    let := cBhat
    let := cKhat
    ∃ mhat : C.preimage B →* C.preimage M,
      Continuous mhat ∧
      (∀ x : C.preimage M,
        mhat (Subgroup.inclusion (Subgroup.comap_mono (hM.le.trans inf_le_left)) x) = x) ∧
      (∀ x, C.proj.subgroupComap M (mhat x) = m (C.proj.subgroupComap B x)) ∧
      ∃ (bhat : Ghat → C.preimage B) (khat : Ghat → C.preimage K),
        ContMDiff 𝓘(ℝ, Ehat) 𝓘(ℝ, EB) ∞ bhat ∧
        ContMDiff 𝓘(ℝ, Ehat) 𝓘(ℝ, EK) ∞ khat ∧
        (∀ g, (bhat g : Ghat) * (khat g : Ghat) = g) ∧
        ∀ (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
          [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
          (δ : Representation ℂ (C.preimage M) W) [Representation.IsIrreducible δ]
          (μ : Representation ℂ (C.preimage K) W),
          (∀ v : W, ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, W) ∞
            (fun x : C.preimage K ↦ μ x v)) →
          μ.comp (Subgroup.inclusion (Subgroup.comap_mono (hM.le.trans inf_le_right))) = δ →
          ∀ (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ),
            let loghat := logA.comp (C.proj.subgroupComap B)
            let P := normalizedPrincipalSeries 𝓘(ℝ, Ehat)
              (C.preimage B) (C.preimage K) mhat loghat δ positiveRoots ν
            let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
            IsSmoothLocallyFinite (I := 𝓘(ℝ, EK)) P.toRepresentation ∧
              IsAdmissible (I := 𝓘(ℝ, EK)) P.toRepresentation ∧
              Module.finrank ℂ (Representation.IntertwiningMap μ P.toRepresentation) = 1 ∧
              HasDistinguishedJointTypeSubquotient μ P.toRepresentation
                (normalizedPrincipalSeriesLieAction 𝓘(ℝ, Ehat)
                  (C.preimage B) (C.preimage K) mhat loghat δ positiveRoots ν) := by
  dsimp only
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, EG) ∞
  let : IsTopologicalGroup Ghat := topologicalGroup_of_lieGroup 𝓘(ℝ, Ehat) ∞
  let : IsTopologicalGroup B := topologicalGroup_of_lieGroup 𝓘(ℝ, EB) ∞
  let cBhat := coverPreimageChartedSpace (V := EB) C B hC.1
  let cKhat := coverPreimageChartedSpace (V := EK) C K hC.1
  let := cBhat
  let := cKhat
  let : LieGroup 𝓘(ℝ, EB) ∞ (C.preimage B) := coverPreimage_lieGroup C B hC.1
  let : LieGroup 𝓘(ℝ, EK) ∞ (C.preimage K) := coverPreimage_lieGroup C K hC.1
  let : CompactSpace (C.preimage K) := preimage_compactSpace C K hC.1
  let : Finite C.proj.ker := proj_ker_finite C
  let : Finite (C.preimage M) := finite_comap_of_finite_ker C.proj M
  have hMhat : C.preimage M = C.preimage B ⊓ C.preimage K := by
    change M.comap C.proj = B.comap C.proj ⊓ K.comap C.proj
    rw [hM, Subgroup.comap_inf]
  obtain ⟨mhat, hmhat, hcomm, hfix⟩ := exists_preimage_inducing_cartan_projection
    C.proj hC.1 B M (hM.le.trans inf_le_left) m hm hret
  let qB : C.preimage B →* B := C.proj.subgroupComap B
  let qN := qB.subgroupComap m.ker
  obtain ⟨s, ⟨hs, hsp, _⟩, _⟩ :=
    existsUnique_covering_section_of_simplyConnected qN
      ((hC.1.restrictPreimage (B : Set G)).restrictPreimage (m.ker : Set B))
  let β (x : Ghat) : m.ker := ⟨b (C.proj x), hbm (C.proj x)⟩
  have hβ : Continuous β := (hb.continuous.comp hC.1.continuous).subtype_mk _
  let ℓ (x : Ghat) : Ghat := ((s (β x) : C.preimage B) : Ghat)
  have hℓ : Continuous ℓ :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (hs.comp hβ))
  have hℓp (x : Ghat) : C.proj (ℓ x) = (b (C.proj x) : G) :=
    congrArg (fun y : m.ker ↦ ((y : B) : G)) (DFunLike.congr_fun hsp (β x))
  have hpB := coverPreimage_proj_isLocalDiffeomorph (V := EB) C B hC.1
  have hpK := coverPreimage_proj_isLocalDiffeomorph (V := EK) C K hC.1
  obtain ⟨bhat, khat, hbhat, hkhat, hprod⟩ := exists_smooth_cover_product_factors
    (IG := 𝓘(ℝ, EG)) (IE := 𝓘(ℝ, Ehat)) C B K hC.2 hpB hpK b k hBK hb hk ℓ hℓ hℓp
  refine ⟨mhat, hmhat, hfix, hcomm, bhat, khat, hbhat, hkhat, hprod, ?_⟩
  intro W _ _ _ _ _ δ _ μ hμ hres positiveRoots ν
  have hloghat : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞
      (fun y : C.preimage B ↦ (logA (C.proj.subgroupComap B y)).toAdd) :=
    hlog.comp hpB.contMDiff
  have hloghatM : (logA.comp (C.proj.subgroupComap B)).comp
      (Subgroup.inclusion (hMhat.le.trans inf_le_left)) = 1 := by
    apply MonoidHom.ext
    intro x
    exact DFunLike.congr_fun hlogM (C.proj.subgroupComap M x)
  exact normalizedPrincipalSeries_properties_of_cartan_retraction
    (C.preimage B) (C.preimage K) (C.preimage M) hMhat
    mhat (logA.comp (C.proj.subgroupComap B)) hmhat hloghat hfix hloghatM
    bhat khat hprod hbhat hkhat δ μ hμ hres positiveRoots ν

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- A smooth compact type with irreducible Cartan restriction determines
the inducing type whenever it occurs in a subquotient of the normalized
principal series. The comparison is on the given Cartan subgroup.

Blueprint: unitary_shimura.original_distinguished_principal_series
-/
theorem nonempty_equiv_inducingType_of_normalizedPrincipalSeries_subquotient
    {EG EB EK G A W U S Q : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (B K M : Subgroup G) [Finite M] [CompactSpace K] (hM : M = B ⊓ K)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (hret : ∀ x : M, m (Subgroup.inclusion (hM.le.trans inf_le_left) x) = x)
    (hlogM : logA.comp (Subgroup.inclusion (hM.le.trans inf_le_left)) = 1)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (δ : Representation ℂ M W) [Representation.IsIrreducible δ]
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    (μ : Representation ℂ K U)
    [Representation.IsIrreducible (μ.comp (Subgroup.inclusion (hM.le.trans inf_le_right)))]
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) (inferInstance : Module.Finite ℂ U) μ)
    [AddCommGroup S] [Module ℂ S] [Module ℝ S] [IsScalarTower ℝ ℂ S]
    [AddCommGroup Q] [Module ℂ Q]
    (τ : Representation ℂ K S) (η : Representation ℂ K Q) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ positiveRoots ν
    ∀ (j : τ.IntertwiningMap P.toRepresentation), Function.Injective j →
      ∀ (q : τ.IntertwiningMap η), Function.Surjective q →
        ∀ (f : μ.IntertwiningMap η), f ≠ 0 →
          Nonempty (Representation.Equiv (μ.comp (Subgroup.inclusion (hM.le.trans inf_le_right))) δ) := by
  intro P j hj q hq f hf
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, EK) ∞
  let : DiscreteTopology M := Finite.instDiscreteTopology
  let C := B.comap K.subtype
  let jB : C →* B := K.subtype.subgroupComap B
  let jK : M →* K := Subgroup.inclusion (hM.le.trans inf_le_right)
  let iC : C →* M := (K.subtype.comp C.subtype).codRestrict M (fun x ↦ by
    rw [hM]
    exact ⟨x.property, x.val.property⟩)
  let iM (x : M) : C :=
    ⟨⟨x, (hM.le.trans inf_le_right) x.property⟩, (hM.le.trans inf_le_left) x.property⟩
  have hiC : Function.Surjective iC := fun x ↦ ⟨iM x, rfl⟩
  let σ := normalizedInducingRepresentation m logA δ positiveRoots ν
  have hσC : σ.comp jB = δ.comp iC := by
    have hmj : m.comp jB = iC := MonoidHom.ext fun x ↦ hret (iC x)
    have hlogj : logA.comp jB = 1 := MonoidHom.ext fun x ↦ DFunLike.congr_fun hlogM (iC x)
    rw [normalizedInducingRepresentation_comp m logA δ positiveRoots ν jB hlogj, hmj]
  have hμC : μ.comp C.subtype = (μ.comp jK).comp iC := rfl
  let : Representation.IsIrreducible (σ.comp jB) :=
    hσC.symm ▸ isIrreducible_comp_surjective δ iC hiC
  let : Representation.IsIrreducible (μ.comp C.subtype) :=
    hμC.symm ▸ isIrreducible_comp_surjective (μ.comp jK) iC hiC
  have hi : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (K.subtype : K → G) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom K.subtype continuous_subtype_val
  have hσ (v : W) : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, W) ∞ (fun x : B ↦ σ x v) :=
    contMDiff_normalizedInducingRepresentation 𝓘(ℝ, EB) m logA δ positiveRoots ν hm hlog v
  obtain ⟨e⟩ := nonempty_equiv_restriction_of_smoothFiniteCoinduced_subquotient
    𝓘(ℝ, EG) B K 𝓘(ℝ, EB) 𝓘(ℝ, EK) σ hi b k hBK hb hk hσ μ hμ τ η j hj q hq f hf
  let e' : Representation.Equiv (μ.comp C.subtype) (δ.comp iC) := hσC ▸ e
  let T : Representation.IntertwiningMap (μ.comp jK) δ :=
    ⟨e'.toLinearEquiv.toLinearMap, fun x ↦ LinearMap.ext fun u ↦
      e'.toIntertwiningMap.isIntertwining (μ.comp C.subtype) (δ.comp iC) (iM x) u⟩
  exact ⟨T.ofBijective e'.bijective⟩

end Langlands.RealCoveringGroups


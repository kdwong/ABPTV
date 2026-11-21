import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductCompactPetiteLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductCompactSphericalMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductWeylSign
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductRootSystemWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylBaseIndependence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothExternalTensorGroupDecomposition
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorGroupIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteMultiplicityTransfer

/-! # Spherical petite classification of compact products -/

noncomputable section

open Representation RootPairing
open scoped ContDiff Manifold MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

local instance (priority := 25) productSphericalPetiteRealModule
    (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance (priority := 25) productSphericalPetiteScalarTower
    (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

set_option quotPrecheck false in
local notation "W[" A "," K "]" =>
  ↥(K ⊓ Subgroup.normalizer (A : Set _)) ⧸ Subgroup.subgroupOf A (K ⊓ Subgroup.normalizer (A : Set _))
local notation "tr[" A "," K "]" => Representation.trivial ℂ ↥(A ⊓ K) ℂ
local notation "sph[" A "," K "," ρ "]" =>
  compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A K)
local notation "mult[" A "," K "," ρ "]" => CompactMultiplicity A K tr[A, K] ρ
set_option quotPrecheck false in
local notation "iM[" A "," K "]" =>
  Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)

private theorem sphericalMultiplicity_nontrivial_iff
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (A K : Subgroup G) [Finite ↥(A ⊓ K)] (ρ : Representation ℂ K V) :
    Nontrivial mult[A, K, ρ] ↔
      ∃ j : IntertwiningMap tr[A, K] (ρ.comp iM[A, K]), Function.Injective j := by
  let : Fintype ↥(A ⊓ K) := Fintype.ofFinite _
  constructor
  · intro h
    letI := h
    obtain ⟨f, hf⟩ := exists_ne (0 : mult[A, K, ρ])
    exact exists_trivial_intertwiner_of_invariant_functional ↥(A ⊓ K) _ f hf
  · rintro ⟨j, hj⟩
    have hj₀ : j 1 ≠ 0 := fun h ↦ one_ne_zero (hj (h.trans (map_zero j).symm))
    exact nontrivial_trivial_intertwiningMap_of_fixed (ρ.comp iM[A, K]) (j 1) hj₀
      (fun g ↦ (j.isIntertwining _ _ g 1).symm)

section Realization

variable {G E X ι R U V : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
  [Fintype R] [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup V] [Module ℝ V]
  (P : RootPairing R ℝ U V) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  (A K : Subgroup G) [TopologicalSpace K] [ChartedSpace X K] [LieGroup I ∞ K] [CompactSpace K]
  (Z : ι → GroupLieAlgebra I K) (w : W[A, K] ≃* P.weylGroup)

set_option maxHeartbeats 1800000 in
private theorem realize_whole_sphericalMultiplicity
    (hc : SphericalPetiteClassification (I := I) P b A K Z w)
    (σ : FDRep ℂ W[A, K]) (hσ : IsIrreducible σ.ρ)
    (hp : IsPetiteWeylRepresentation P b (σ.ρ.comp w.symm.toMonoidHom)) :
    ∃ (τ : FDRep ℂ K)
      (hs : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
      (hi : IsIrreducible τ.ρ),
      compactTypeMk τ hs hi ∈ petiteCompactTypes (IK := I) A K Z tr[A, K] ∧
        Nonempty (Representation.Equiv (A := ℂ) (G := W[A, K]) (V := ↥σ)
          (W := mult[A, K, τ.ρ]) σ.ρ sph[A, K, τ.ρ]) := by
  have hm := (hc.1 σ hσ).mpr hp
  obtain ⟨τ, hs, hi, ht, j, hj⟩ := (weylTypeMk_mem_petiteWeylConstituents_iff (IK := I) A K Z tr[A, K]
    (trivial_comp_cartan_inclusion A K) σ hσ).mp hm
  letI : IsIrreducible sph[A, K, τ.ρ] := (hc.2 τ hs hi ht).1
  have hj₀ : j ≠ 0 := by
    letI : Nontrivial (Representation.asModule σ.ρ) := by
      letI := hσ
      exact IsSimpleModule.nontrivial ℂ[W[A, K]] _
    letI : Nontrivial σ := (Representation.asModuleEquiv σ.ρ).symm.toEquiv.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : σ)
    intro h
    exact hx (hj (by rw [h, map_zero]; rfl))
  exact ⟨τ, hs, hi, ht, ⟨j.ofBijective ⟨hj,
    (IsIrreducible.surjective_or_eq_zero j).resolve_right hj₀⟩⟩⟩

end Realization

section Reindex

variable {G E X ι κ R U V : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
  [Fintype R] [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup V] [Module ℝ V]
  (P : RootPairing R ℝ U V) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  (A K : Subgroup G) [TopologicalSpace K] [ChartedSpace X K] [LieGroup I ∞ K] [CompactSpace K]

set_option maxHeartbeats 2400000 in
/-- Surjective reindexing of the compact tangent family preserves
the spherical petite classification.

Blueprint: unitary_shimura.product_spherical_petite_classification
-/
theorem sphericalPetiteClassification_reindex_iff
    (Z : ι → GroupLieAlgebra I K) (w : W[A, K] ≃* P.weylGroup)
    (f : κ → ι) (hf : Function.Surjective f) :
    SphericalPetiteClassification (I := I) P b A K (Z ∘ f) w ↔
      SphericalPetiteClassification (I := I) P b A K Z w := by
  have hlevel : HasCompactTypeLevelAtMost (Z ∘ f) 2 = HasCompactTypeLevelAtMost Z 2 := by
    funext τ
    apply propext
    induction τ using Quotient.inductionOn with
    | h τ =>
      change HasRepresentationLevelAtMost inferInstance τ.obj.ρ τ.property.1 (Z ∘ f) 2 ↔
        HasRepresentationLevelAtMost inferInstance τ.obj.ρ τ.property.1 Z 2
      constructor
      · rintro ⟨hc, h⟩
        refine ⟨hc, fun i z hz ↦ ?_⟩
        obtain ⟨j, rfl⟩ := hf i
        exact h j z hz
      · rintro ⟨hc, h⟩
        exact ⟨hc, fun j z hz ↦ h (f j) z hz⟩
  have hcompact : petiteCompactTypes (IK := I) A K (Z ∘ f) tr[A, K] =
      petiteCompactTypes (IK := I) A K Z tr[A, K] := by
    unfold petiteCompactTypes
    rw [hlevel]
  have hweyl : petiteWeylConstituents (IK := I) A K (Z ∘ f) tr[A, K]
      (trivial_comp_cartan_inclusion A K) = petiteWeylConstituents (IK := I) A K Z
        tr[A, K] (trivial_comp_cartan_inclusion A K) := by
    unfold petiteWeylConstituents
    rw [hcompact]
  unfold SphericalPetiteClassification
  rw [hcompact, hweyl]

end Reindex

private def tensorRepresentationEquivComp
    {M G₁ G₂ X₁ X₂ Y₁ Y₂ : Type*} [Group M] [Group G₁] [Group G₂]
    [AddCommGroup X₁] [Module ℂ X₁] [AddCommGroup X₂] [Module ℂ X₂]
    [AddCommGroup Y₁] [Module ℂ Y₁] [AddCommGroup Y₂] [Module ℂ Y₂]
    {ρ₁ : Representation ℂ G₁ X₁} {ρ₂ : Representation ℂ G₂ X₂}
    {σ₁ : Representation ℂ G₁ Y₁} {σ₂ : Representation ℂ G₂ Y₂}
    (p : M →* G₁) (q : M →* G₂)
    (e₁ : Representation.Equiv ρ₁ σ₁) (e₂ : Representation.Equiv ρ₂ σ₂) :
    Representation.Equiv (Representation.tprod (ρ₁.comp p) (ρ₂.comp q))
      (Representation.tprod (σ₁.comp p) (σ₂.comp q)) := by
  let f : IntertwiningMap (Representation.tprod (ρ₁.comp p) (ρ₂.comp q))
      (Representation.tprod (σ₁.comp p) (σ₂.comp q)) :=
    tensorIntertwiningMapComp p q e₁.toIntertwiningMap e₂.toIntertwiningMap
  exact f.ofBijective (TensorProduct.congr e₁.toLinearEquiv e₂.toLinearEquiv).bijective

section Product

variable {G H E F EP X Y XP ι κ R R₁ R₂ U V U₁ V₁ U₂ V₂ : Type*}
  [Group G] [Group H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y] {J : ModelWithCorners ℝ F Y}
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace XP] {IP : ModelWithCorners ℝ EP XP}
  (A K : Subgroup G) (B L : Subgroup H)
  [TopologicalSpace K] [ChartedSpace X K] [LieGroup I ∞ K] [CompactSpace K]
  [TopologicalSpace L] [ChartedSpace Y L] [LieGroup J ∞ L] [CompactSpace L]
  [TopologicalSpace ↥(K.prod L)] [ChartedSpace XP ↥(K.prod L)]
  [LieGroup IP ∞ ↥(K.prod L)] [CompactSpace ↥(K.prod L)]
  [Finite ↥(A ⊓ K)] [Finite ↥(B ⊓ L)]
  [Fintype R] [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [AddCommGroup V] [Module ℝ V]
  [Fintype R₁] [AddCommGroup U₁] [Module ℝ U₁] [FiniteDimensional ℝ U₁]
  [AddCommGroup V₁] [Module ℝ V₁]
  [Fintype R₂] [AddCommGroup U₂] [Module ℝ U₂] [FiniteDimensional ℝ U₂]
  [AddCommGroup V₂] [Module ℝ V₂]
  (P : RootPairing R ℝ U V) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  (P₁ : RootPairing R₁ ℝ U₁ V₁) [P₁.IsRootSystem] [P₁.IsCrystallographic] [P₁.IsReduced] (b₁ : P₁.Base)
  (P₂ : RootPairing R₂ ℝ U₂ V₂) [P₂.IsRootSystem] [P₂.IsCrystallographic] [P₂.IsReduced] (b₂ : P₂.Base)

local notation "Aₚ" => A.prod B
local notation "Kₚ" => K.prod L
local notation "eK" => K.prodEquiv L
local notation "q" => productCompactNormalizerQuotientEquiv A K B L
set_option quotPrecheck false in
local notation "q₁" => (MonoidHom.fst (W[A, K]) (W[B, L])).comp (q).toMonoidHom
set_option quotPrecheck false in
local notation "q₂" => (MonoidHom.snd (W[A, K]) (W[B, L])).comp (q).toMonoidHom
set_option quotPrecheck false in
local notation "extRep[" G "," H "," ρ "," σ "]" =>
  Representation.tprod ((ρ).comp (MonoidHom.fst G H)) ((σ).comp (MonoidHom.snd G H))
set_option quotPrecheck false in
local notation "extK[" ρ "," σ "]" => (extRep[K, L, ρ, σ]).comp (eK).toMonoidHom
set_option quotPrecheck false in
local notation "extW[" ρ "," σ "]" => Representation.tprod ((ρ).comp q₁) ((σ).comp q₂)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
private def tensorWeylEquivToCompactProductMultiplicity
    [Finite ↥(A.subgroupOf (K ⊓ Subgroup.normalizer (A : Set G)))]
    [Finite ↥(B.subgroupOf (L ⊓ Subgroup.normalizer (B : Set H)))]
    (a : FDRep ℂ W[A, K]) (d : FDRep ℂ W[B, L]) (ρ : FDRep ℂ K) (σ : FDRep ℂ L)
    (eρ : Representation.Equiv a.ρ sph[A, K, ρ.ρ])
    (eσ : Representation.Equiv d.ρ sph[B, L, σ.ρ]) :
    Representation.Equiv extW[a.ρ, d.ρ] sph[Aₚ, Kₚ, extK[ρ.ρ, σ.ρ]] := by
  let E := @tensorRepresentationEquivComp W[Aₚ, Kₚ] W[A, K] W[B, L]
    a d mult[A, K, ρ.ρ] mult[B, L, σ.ρ]
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    a.ρ d.ρ sph[A, K, ρ.ρ] sph[B, L, σ.ρ] q₁ q₂ eρ eσ
  exact E.trans (externalTensorCompactSphericalMultiplicityEquiv A K B L ρ.ρ σ.ρ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 12000000 in
private theorem sphericalPetiteClassification_prod_of_level_and_weyl
    (heK : ContMDiff IP (I.prod J) ∞ (eK))
    (heKi : ContMDiff (I.prod J) IP ∞ (eK).symm)
    (Z₁ : ι → GroupLieAlgebra I K) (Z₂ : κ → GroupLieAlgebra J L)
    (Z : ι ⊕ κ → GroupLieAlgebra IP Kₚ)
    (w : W[Aₚ, Kₚ] ≃* P.weylGroup) (w₁ : W[A, K] ≃* P₁.weylGroup)
    (w₂ : W[B, L] ≃* P₂.weylGroup)
    (hc₁ : SphericalPetiteClassification (I := I) P₁ b₁ A K Z₁ w₁)
    (hc₂ : SphericalPetiteClassification (I := J) P₂ b₂ B L Z₂ w₂)
    (hW : ∀ {D₁ D₂ : Type} [AddCommGroup D₁] [Module ℂ D₁] [Nontrivial D₁]
      [AddCommGroup D₂] [Module ℂ D₂] [Nontrivial D₂]
      (ρ : Representation ℂ W[A, K] D₁) (σ : Representation ℂ W[B, L] D₂),
      IsPetiteWeylRepresentation P b ((extW[ρ, σ]).comp w.symm.toMonoidHom) ↔
        IsPetiteWeylRepresentation P₁ b₁ (ρ.comp w₁.symm.toMonoidHom) ∧
        IsPetiteWeylRepresentation P₂ b₂ (σ.comp w₂.symm.toMonoidHom))
    (compactSmooth : ∀ (ρ : FDRep ℂ K) (σ : FDRep ℂ L),
      IsSmoothFiniteRepresentation (I := I) inferInstance ρ.ρ →
      IsSmoothFiniteRepresentation (I := J) inferInstance σ.ρ →
      IsSmoothFiniteRepresentation (I := I.prod J) inferInstance extRep[K, L, ρ.ρ, σ.ρ])
    (compactLevel : ∀ (ρ : FDRep ℂ K) (σ : FDRep ℂ L)
      (hρ : IsSmoothFiniteRepresentation (I := I) inferInstance ρ.ρ)
      (hσ : IsSmoothFiniteRepresentation (I := J) inferInstance σ.ρ),
      IsIrreducible ρ.ρ → IsIrreducible σ.ρ →
      (HasRepresentationLevelAtMost inferInstance extK[ρ.ρ, σ.ρ]
        ((compactSmooth ρ σ hρ hσ).comp (eK).toMonoidHom heK) Z 2 ↔
        HasRepresentationLevelAtMost inferInstance ρ.ρ hρ Z₁ 2 ∧
          HasRepresentationLevelAtMost inferInstance σ.ρ hσ Z₂ 2)) :
    SphericalPetiteClassification (I := IP) P b Aₚ Kₚ Z w := by
  classical
  let M₁ := A ⊓ K
  let M₂ := B ⊓ L
  let Mₚ := Aₚ ⊓ Kₚ
  let toFactors (m : Mₚ) : M₁ × M₂ :=
    (⟨m.1.1, m.2.1.1, m.2.2.1⟩, ⟨m.1.2, m.2.1.2, m.2.2.2⟩)
  letI : Finite Mₚ := Finite.of_injective toFactors (fun _ _ h ↦
    Subtype.ext (Prod.ext (congrArg (fun a : M₁ × M₂ ↦ a.1.1) h)
      (congrArg (fun a : M₁ × M₂ ↦ a.2.1) h)))
  letI : Finite ↥(A.subgroupOf (K ⊓ Subgroup.normalizer (A : Set G))) :=
    Finite.of_equiv ↥M₁
      ((normalizerCartanIntersectionEquiv A K).trans (MulEquiv.subgroupCongr (inf_comm K A))).symm.toEquiv
  letI : Finite ↥(B.subgroupOf (L ⊓ Subgroup.normalizer (B : Set H))) :=
    Finite.of_equiv ↥M₂
      ((normalizerCartanIntersectionEquiv B L).trans (MulEquiv.subgroupCongr (inf_comm L B))).symm.toEquiv

  have individual (τ : FDRep ℂ Kₚ)
      (hs : IsSmoothFiniteRepresentation (I := IP) inferInstance τ.ρ)
      (hi : IsIrreducible τ.ρ)
      (hp : compactTypeMk τ hs hi ∈ petiteCompactTypes (IK := IP) Aₚ Kₚ Z tr[Aₚ, Kₚ]) :
      IsIrreducible sph[Aₚ, Kₚ, τ.ρ] ∧
        IsPetiteWeylRepresentation P b ((sph[Aₚ, Kₚ, τ.ρ]).comp w.symm.toMonoidHom) := by
    let τ' := FDRep.of (τ.ρ.comp (eK).symm.toMonoidHom)
    letI : IsIrreducible τ'.ρ :=
      (irreducible_comp_surjective_iff _ (eK).symm.surjective τ.ρ).mpr hi
    obtain ⟨ρ, σ, hiρ, hiσ, hsρ, hsσ, ⟨e⟩⟩ :=
      exists_smooth_irreducible_externalTensorProduct_factors τ'
        (hs.comp (eK).symm.toMonoidHom heKi)
    let e' : Representation.Equiv extK[ρ.ρ, σ.ρ] τ.ρ :=
      Representation.Equiv.mk e.toLinearEquiv (fun g ↦ by
        simpa only [τ', FDRep.of_ρ', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          MulEquiv.symm_apply_apply]
          using e.isIntertwining' ((eK) g))
    let s := (compactSmooth ρ σ hsρ hsσ).comp (eK).toMonoidHom heK
    obtain ⟨hl, hfixed⟩ :=
      (compactTypeMk_mem_petiteCompactTypes_iff (IK := IP) Aₚ Kₚ Z tr[Aₚ, Kₚ] τ hs hi).mp hp
    have hlevτ := (hasCompactTypeLevelAtMost_mk Z 2 τ hs hi).mp hl
    have hlev := (hasRepresentationLevelAtMost_iff_of_equiv inferInstance inferInstance
      extK[ρ.ρ, σ.ρ] τ.ρ s hs e' Z 2).mpr hlevτ
    obtain ⟨hL, hR⟩ := (compactLevel ρ σ hsρ hsσ hiρ hiσ).mp hlev
    let es := (externalTensorCompactSphericalMultiplicityEquiv A K B L ρ.ρ σ.ρ).trans
      (compactMultiplicityRepresentationCongr (trivial_comp_cartan_inclusion Aₚ Kₚ) e')
    letI : Nontrivial mult[Aₚ, Kₚ, τ.ρ] :=
      (sphericalMultiplicity_nontrivial_iff Aₚ Kₚ τ.ρ).mpr hfixed
    letI : Nontrivial (mult[A, K, ρ.ρ] ⊗[ℂ] mult[B, L, σ.ρ]) :=
      es.symm.injective.nontrivial
    have hN₁ : Nontrivial mult[A, K, ρ.ρ] := by
      by_contra h
      letI := not_nontrivial_iff_subsingleton.mp h
      exact false_of_nontrivial_of_subsingleton (mult[A, K, ρ.ρ] ⊗[ℂ] mult[B, L, σ.ρ])
    have hN₂ : Nontrivial mult[B, L, σ.ρ] := by
      by_contra h
      letI := not_nontrivial_iff_subsingleton.mp h
      exact false_of_nontrivial_of_subsingleton (mult[A, K, ρ.ρ] ⊗[ℂ] mult[B, L, σ.ρ])
    have hpρ : compactTypeMk ρ hsρ hiρ ∈ petiteCompactTypes (IK := I) A K Z₁ tr[A, K] :=
      (compactTypeMk_mem_petiteCompactTypes_iff (IK := I) A K Z₁ tr[A, K] ρ hsρ hiρ).mpr
        ⟨(hasCompactTypeLevelAtMost_mk Z₁ 2 ρ hsρ hiρ).mpr hL,
          (sphericalMultiplicity_nontrivial_iff A K ρ.ρ).mp hN₁⟩
    have hpσ : compactTypeMk σ hsσ hiσ ∈ petiteCompactTypes (IK := J) B L Z₂ tr[B, L] :=
      (compactTypeMk_mem_petiteCompactTypes_iff (IK := J) B L Z₂ tr[B, L] σ hsσ hiσ).mpr
        ⟨(hasCompactTypeLevelAtMost_mk Z₂ 2 σ hsσ hiσ).mpr hR,
          (sphericalMultiplicity_nontrivial_iff B L σ.ρ).mp hN₂⟩
    obtain ⟨hir₁, hpet₁⟩ := hc₁.2 ρ hsρ hiρ hpρ
    obtain ⟨hir₂, hpet₂⟩ := hc₂.2 σ hsσ hiσ hpσ
    letI := hir₁
    letI := hir₂
    letI : IsIrreducible extW[sph[A, K, ρ.ρ], sph[B, L, σ.ρ]] :=
      (irreducible_comp_surjective_iff _ (q).surjective _).mpr
        (irreducible_externalTensorProduct sph[A, K, ρ.ρ] sph[B, L, σ.ρ])
    letI := hN₁
    letI := hN₂
    exact ⟨irreducible_of_representationEquiv es.symm,
      petiteWeyl_of_equiv_pullback P b es.symm w.symm.toMonoidHom
        ((hW sph[A, K, ρ.ρ] sph[B, L, σ.ρ]).mpr ⟨hpet₁, hpet₂⟩)⟩

  refine ⟨?_, individual⟩
  intro υ hiυ
  refine (weylTypeMk_mem_petiteWeylConstituents_iff (IK := IP) Aₚ Kₚ Z tr[Aₚ, Kₚ]
    (trivial_comp_cartan_inclusion Aₚ Kₚ) υ hiυ).trans ?_
  constructor
  · rintro ⟨τ, hs, hi, hp, j, hj⟩
    obtain ⟨hM, hpet⟩ := individual τ hs hi hp
    letI := hM
    letI := hiυ
    letI : Nontrivial (Representation.asModule υ.ρ) := IsSimpleModule.nontrivial ℂ[W[Aₚ, Kₚ]] _
    letI : Nontrivial υ := (Representation.asModuleEquiv υ.ρ).symm.toEquiv.nontrivial
    have hj₀ : j ≠ 0 := by
      obtain ⟨v, hv⟩ := exists_ne (0 : υ)
      intro h
      exact hv (hj (by rw [h, map_zero]; rfl))
    let e := j.ofBijective ⟨hj, (IsIrreducible.surjective_or_eq_zero j).resolve_right hj₀⟩
    exact petiteWeyl_of_equiv_pullback P b e w.symm.toMonoidHom hpet
  · intro hp
    let υ' := FDRep.of (υ.ρ.comp (q).symm.toMonoidHom)
    letI : IsIrreducible υ'.ρ :=
      (irreducible_comp_surjective_iff _ (q).symm.surjective υ.ρ).mpr hiυ
    obtain ⟨a, d, hia, hid, ⟨e⟩⟩ := exists_irreducible_externalTensorProduct_factors υ'
    let e' : Representation.Equiv extW[a.ρ, d.ρ] υ.ρ :=
      Representation.Equiv.mk e.toLinearEquiv (fun g ↦ by
        simpa only [υ', FDRep.of_ρ', Representation.tprod_apply, MonoidHom.comp_apply,
          MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
          using e.isIntertwining' ((q) g))
    letI := hia
    letI := hid
    letI : Nontrivial (Representation.asModule a.ρ) := IsSimpleModule.nontrivial ℂ[W[A, K]] _
    letI : Nontrivial (Representation.asModule d.ρ) := IsSimpleModule.nontrivial ℂ[W[B, L]] _
    letI : Nontrivial a := (Representation.asModuleEquiv a.ρ).symm.toEquiv.nontrivial
    letI : Nontrivial d := (Representation.asModuleEquiv d.ρ).symm.toEquiv.nontrivial
    obtain ⟨hpa, hpd⟩ := (hW a.ρ d.ρ).mp
      (petiteWeyl_of_equiv_pullback P b e' w.symm.toMonoidHom hp)
    obtain ⟨ρ, hsρ, hiρ, htρ, ⟨eρ⟩⟩ :=
      realize_whole_sphericalMultiplicity (I := I) P₁ b₁ A K Z₁ w₁ hc₁ a hia hpa
    obtain ⟨σ, hsσ, hiσ, htσ, ⟨eσ⟩⟩ :=
      realize_whole_sphericalMultiplicity (I := J) P₂ b₂ B L Z₂ w₂ hc₂ d hid hpd
    let τ := FDRep.of extK[ρ.ρ, σ.ρ]
    have hs : IsSmoothFiniteRepresentation (I := IP) inferInstance τ.ρ :=
      (compactSmooth ρ σ hsρ hsσ).comp (eK).toMonoidHom heK
    letI := hiρ
    letI := hiσ
    have hi : IsIrreducible τ.ρ :=
      (irreducible_comp_surjective_iff _ (eK).surjective _).mpr
        (irreducible_externalTensorProduct ρ.ρ σ.ρ)
    have hlρ := ((compactTypeMk_mem_petiteCompactTypes_iff (IK := I) A K Z₁ tr[A, K] ρ hsρ hiρ).mp htρ).1
    have hlσ := ((compactTypeMk_mem_petiteCompactTypes_iff (IK := J) B L Z₂ tr[B, L] σ hsσ hiσ).mp htσ).1
    have hlev := (compactLevel ρ σ hsρ hsσ hiρ hiσ).mpr
      ⟨(hasCompactTypeLevelAtMost_mk Z₁ 2 ρ hsρ hiρ).mp hlρ,
        (hasCompactTypeLevelAtMost_mk Z₂ 2 σ hsσ hiσ).mp hlσ⟩
    let es : Representation.Equiv υ.ρ sph[Aₚ, Kₚ, τ.ρ] :=
      e'.symm.trans (tensorWeylEquivToCompactProductMultiplicity A K B L a d ρ σ eρ eσ)
    letI := hiυ
    letI : Nontrivial (Representation.asModule υ.ρ) := IsSimpleModule.nontrivial ℂ[W[Aₚ, Kₚ]] _
    letI : Nontrivial υ := (Representation.asModuleEquiv υ.ρ).symm.toEquiv.nontrivial
    have hM : Nontrivial mult[Aₚ, Kₚ, τ.ρ] := es.injective.nontrivial
    have hτ : compactTypeMk τ hs hi ∈ petiteCompactTypes (IK := IP) Aₚ Kₚ Z tr[Aₚ, Kₚ] :=
      (compactTypeMk_mem_petiteCompactTypes_iff (IK := IP) Aₚ Kₚ Z tr[Aₚ, Kₚ] τ hs hi).mpr
        ⟨(hasCompactTypeLevelAtMost_mk Z 2 τ hs hi).mpr hlev,
          (sphericalMultiplicity_nontrivial_iff Aₚ Kₚ τ.ρ).mp hM⟩
    exact ⟨τ, hs, hi, hτ, es.toIntertwiningMap, es.injective⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 12000000 in
/-- Both spherical petite assertions pass to the compact product.
The Weyl condition is compared under the actual product isomorphism,
and the compact generators are the tangents of the two families
included in their respective factors.

Blueprint: unitary_shimura.product_spherical_petite_classification
-/
theorem sphericalPetiteClassification_prod
    [IsEmpty P.EmbeddedG2] [IsEmpty P₁.EmbeddedG2] [IsEmpty P₂.EmbeddedG2]
    (heK : ContMDiff IP (I.prod J) ∞ (eK))
    (heKi : ContMDiff (I.prod J) IP ∞ (eK).symm)
    (γ : ι → ℝ → K) (η : κ → ℝ → L)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (hη : ∀ j, ContMDiff 𝓘(ℝ, ℝ) J ∞ (η j))
    (hγ₀ : ∀ i, γ i 0 = 1) (hη₀ : ∀ j, η j 0 = 1)
    (w : W[Aₚ, Kₚ] ≃* P.weylGroup) (w₁ : W[A, K] ≃* P₁.weylGroup)
    (w₂ : W[B, L] ≃* P₂.weylGroup)
    (hc₁ : SphericalPetiteClassification (I := I) P₁ b₁ A K
      (fun i ↦ rootCompactGenerator (I := I) (γ i) (hγ₀ i)) w₁)
    (hc₂ : SphericalPetiteClassification (I := J) P₂ b₂ B L
      (fun j ↦ rootCompactGenerator (I := J) (η j) (hη₀ j)) w₂)
    (f : R₁ ⊕ R₂ ≃ R)
    (hb₁ : ∀ i, f (.inl i) ∈ b.support ↔ i ∈ b₁.support)
    (hb₂ : ∀ i, f (.inr i) ∈ b.support ↔ i ∈ b₂.support)
    (ha₁ : ∀ i j, AreAdjacentRoots P (f (.inl i)) (f (.inl j)) ↔ AreAdjacentRoots P₁ i j)
    (ha₂ : ∀ i j, AreAdjacentRoots P (f (.inr i)) (f (.inr j)) ↔ AreAdjacentRoots P₂ i j)
    (hcross₁ : ∀ i j, ¬ AreAdjacentRoots P (f (.inl i)) (f (.inr j)))
    (hcross₂ : ∀ i j, ¬ AreAdjacentRoots P (f (.inr j)) (f (.inl i)))
    (hreflect₁ : ∀ i, (q) (w.symm (weylGroup.ofIdx P (f (.inl i)))) =
      (w₁.symm (weylGroup.ofIdx P₁ i), 1))
    (hreflect₂ : ∀ j, (q) (w.symm (weylGroup.ofIdx P (f (.inr j)))) =
      (1, w₂.symm (weylGroup.ofIdx P₂ j))) :
    let r₀ : ι ⊕ κ → ℝ → K × L :=
      Sum.elim (fun i t ↦ (γ i t, 1)) (fun j t ↦ (1, η j t))
    let r : ι ⊕ κ → ℝ → Kₚ := fun i t ↦ (eK).symm (r₀ i t)
    let hr : ∀ i, r i 0 = 1 := by
      rintro (i | j)
      · have h : r₀ (.inl i) 0 = (1 : K × L) := Prod.ext (hγ₀ i) rfl
        exact (congrArg (eK).symm h).trans (map_one (eK).symm)
      · have h : r₀ (.inr j) 0 = (1 : K × L) := Prod.ext rfl (hη₀ j)
        exact (congrArg (eK).symm h).trans (map_one (eK).symm)
    SphericalPetiteClassification (I := IP) P b Aₚ Kₚ
      (fun i ↦ rootCompactGenerator (I := IP) (r i) (hr i)) w := by
  classical
  intro r₀ r hr
  let Z₁ i := rootCompactGenerator (I := I) (γ i) (hγ₀ i)
  let Z₂ j := rootCompactGenerator (I := J) (η j) (hη₀ j)
  let Z i := rootCompactGenerator (I := IP) (r i) (hr i)
  let p := ((w.symm.trans (q)).trans (w₁.prodCongr w₂)).toMonoidHom
  have hr₁ (i) : p (weylGroup.ofIdx P (f (.inl i))) = (weylGroup.ofIdx P₁ i, 1) := by
    change (w₁ ((q) (w.symm (weylGroup.ofIdx P (f (.inl i))))).1,
      w₂ ((q) (w.symm (weylGroup.ofIdx P (f (.inl i))))).2) = _
    rw [hreflect₁]
    simp
  have hr₂ (j) : p (weylGroup.ofIdx P (f (.inr j))) = (1, weylGroup.ofIdx P₂ j) := by
    change (w₁ ((q) (w.symm (weylGroup.ofIdx P (f (.inr j))))).1,
      w₂ ((q) (w.symm (weylGroup.ofIdx P (f (.inr j))))).2) = _
    rw [hreflect₂]
    simp
  have hW {D₁ D₂ : Type} [AddCommGroup D₁] [Module ℂ D₁] [Nontrivial D₁]
      [AddCommGroup D₂] [Module ℂ D₂] [Nontrivial D₂]
      (ρ : Representation ℂ W[A, K] D₁) (σ : Representation ℂ W[B, L] D₂) :
      IsPetiteWeylRepresentation P b ((extW[ρ, σ]).comp w.symm.toMonoidHom) ↔
        IsPetiteWeylRepresentation P₁ b₁ (ρ.comp w₁.symm.toMonoidHom) ∧
        IsPetiteWeylRepresentation P₂ b₂ (σ.comp w₂.symm.toMonoidHom) := by
    let ρ₁ := ρ.comp w₁.symm.toMonoidHom
    let σ₂ := σ.comp w₂.symm.toMonoidHom
    have h := isPetiteWeylRepresentation_externalTensor_iff
      P P₁ P₂ b b₁ b₂ p f hb₁ hb₂ ha₁ ha₂ hcross₁ hcross₂ hr₁ hr₂ ρ₁ σ₂
    have he : (extRep[P₁.weylGroup, P₂.weylGroup, ρ₁, σ₂]).comp p =
        (extW[ρ, σ]).comp w.symm.toMonoidHom := by
      apply MonoidHom.ext
      intro g
      let x := (q) (w.symm g)
      change TensorProduct.map (ρ (w₁.symm (w₁ x.1))) (σ (w₂.symm (w₂ x.2))) =
        TensorProduct.map (ρ x.1) (σ x.2)
      simp only [MulEquiv.symm_apply_apply]
    rw [← he]
    exact h
  have hr₀ : ∀ i, r₀ i 0 = 1 := by
    rintro (i | j)
    · exact Prod.ext (hγ₀ i) rfl
    · exact Prod.ext rfl (hη₀ j)
  have hsm₀ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (I.prod J) ∞ (r₀ i) := by
    rintro (i | j)
    · exact (hγ i).prodMk contMDiff_const
    · exact contMDiff_const.prodMk (hη j)
  have hsm (i) : ContMDiff 𝓘(ℝ, ℝ) IP ∞ (r i) := heKi.comp (hsm₀ i)
  have compactSmooth (ρ : FDRep ℂ K) (σ : FDRep ℂ L)
      (hρ : IsSmoothFiniteRepresentation (I := I) inferInstance ρ.ρ)
      (hσ : IsSmoothFiniteRepresentation (I := J) inferInstance σ.ρ) :
      IsSmoothFiniteRepresentation (I := I.prod J) inferInstance extRep[K, L, ρ.ρ, σ.ρ] := by
    let fst := MonoidHom.fst (↥K) (↥L)
    let snd := MonoidHom.snd (↥K) (↥L)
    obtain ⟨_, h⟩ := isSmoothFiniteRepresentation_tprod (ρ.ρ.comp fst) (σ.ρ.comp snd)
      inferInstance inferInstance (hρ.comp fst contMDiff_fst) (hσ.comp snd contMDiff_snd)
    exact h

  have compactLevel (ρ : FDRep ℂ K) (σ : FDRep ℂ L)
      (hρ : IsSmoothFiniteRepresentation (I := I) inferInstance ρ.ρ)
      (hσ : IsSmoothFiniteRepresentation (I := J) inferInstance σ.ρ)
      (hiρ : IsIrreducible ρ.ρ) (hiσ : IsIrreducible σ.ρ) :
      HasRepresentationLevelAtMost inferInstance extK[ρ.ρ, σ.ρ]
        ((compactSmooth ρ σ hρ hσ).comp (eK).toMonoidHom heK) Z 2 ↔
        HasRepresentationLevelAtMost inferInstance ρ.ρ hρ Z₁ 2 ∧
          HasRepresentationLevelAtMost inferInstance σ.ρ hσ Z₂ 2 := by
    letI := hiρ
    letI := hiσ
    letI : Nontrivial (Representation.asModule ρ.ρ) := IsSimpleModule.nontrivial ℂ[↥K] _
    letI : Nontrivial (Representation.asModule σ.ρ) := IsSimpleModule.nontrivial ℂ[↥L] _
    letI : Nontrivial ρ := (Representation.asModuleEquiv ρ.ρ).symm.toEquiv.nontrivial
    letI : Nontrivial σ := (Representation.asModuleEquiv σ.ρ).symm.toEquiv.nontrivial
    let τ := extRep[K, L, ρ.ρ, σ.ρ]
    let hs := compactSmooth ρ σ hρ hσ
    let ht := hs.comp (eK).toMonoidHom heK
    have hL := hasRepresentationLevelAtMost_externalTensor_iff
      ρ.ρ σ.ρ hρ hσ hs γ η hγ hη hγ₀ hη₀ 2
    refine Iff.trans ?_ hL
    constructor
    · intro h
      have ht' := hasRepresentationLevelAtMost_comp_of_restricted_rotations inferInstance
        (τ.comp (eK).toMonoidHom) ht (eK).symm.toMonoidHom heKi id r r₀ hsm hsm₀ hr hr₀
        (fun _ _ ↦ rfl) 2 h
      have he : (τ.comp (eK).toMonoidHom).comp (eK).symm.toMonoidHom = τ := by
        apply MonoidHom.ext
        intro g
        change τ ((eK) ((eK).symm g)) = τ g
        rw [MulEquiv.apply_symm_apply]
      simpa only [he] using ht'
    · intro h
      exact hasRepresentationLevelAtMost_comp_of_restricted_rotations inferInstance τ hs
        (eK).toMonoidHom heK id r₀ r hsm₀ hsm hr₀ hr
        (fun i t ↦ (eK).apply_symm_apply (r₀ i t)) 2 h
  exact sphericalPetiteClassification_prod_of_level_and_weyl (IP := IP) A K B L P b P₁ b₁ P₂ b₂
    heK heKi Z₁ Z₂ Z w w₁ w₂ hc₁ hc₂ hW compactSmooth compactLevel

set_option quotPrecheck false in
local notation "N[" A "," K "]" => (K ⊓ Subgroup.normalizer (A : Set _) : Subgroup _)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5500000 in
/-- The product classification for the union of the prescribed
root curves, with the actual product quarter-turn representatives.
The Weyl identification is valid for every simple base.

Blueprint: unitary_shimura.product_spherical_petite_classification
-/
theorem exists_sphericalPetiteClassification_prod_of_root_decomposition
    [IsEmpty P₁.EmbeddedG2] [IsEmpty P₂.EmbeddedG2]
    (heK : ContMDiff IP (I.prod J) ∞ (eK))
    (heKi : ContMDiff (I.prod J) IP ∞ (eK).symm)
    (γ : R₁ → ℝ → K) (η : R₂ → ℝ → L)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (hη : ∀ j, ContMDiff 𝓘(ℝ, ℝ) J ∞ (η j))
    (hγ₀ : ∀ i, γ i 0 = 1) (hη₀ : ∀ j, η j 0 = 1)
    (w₁ : W[A, K] ≃* P₁.weylGroup) (w₂ : W[B, L] ≃* P₂.weylGroup)
    (h₁ : SphericalPetiteClassification (I := I) P₁ b₁ A K
      (fun i ↦ rootCompactGenerator (I := I) (γ i) (hγ₀ i)) w₁)
    (h₂ : SphericalPetiteClassification (I := J) P₂ b₂ B L
      (fun j ↦ rootCompactGenerator (I := J) (η j) (hη₀ j)) w₂)
    (v₁ : R₁ → N[A, K]) (v₂ : R₂ → N[B, L])
    (hv₁ : ∀ i, (v₁ i).val = (γ i (Real.pi / 2)).val)
    (hv₂ : ∀ j, (v₂ j).val = (η j (Real.pi / 2)).val)
    (hw₁ : ∀ i, w₁ (QuotientGroup.mk (v₁ i)) = weylGroup.ofIdx P₁ i)
    (hw₂ : ∀ j, w₂ (QuotientGroup.mk (v₂ j)) = weylGroup.ofIdx P₂ j)
    (e : R₁ ⊕ R₂ ≃ R) (d : U ≃ₗ[ℝ] U₁ × U₂) (c : V ≃ₗ[ℝ] V₁ × V₂)
    (hr₁ : ∀ i, d (P.root (e (.inl i))) = (P₁.root i, 0))
    (hr₂ : ∀ j, d (P.root (e (.inr j))) = (0, P₂.root j))
    (hc₁ : ∀ i, c (P.coroot (e (.inl i))) = (P₁.coroot i, 0))
    (hc₂ : ∀ j, c (P.coroot (e (.inr j))) = (0, P₂.coroot j))
    (hp : ∀ x y, P.toLinearMap x y =
      P₁.toLinearMap (d x).1 (c y).1 + P₂.toLinearMap (d x).2 (c y).2) :
    let r₀ : R₁ ⊕ R₂ → ℝ → K × L :=
      Sum.elim (fun i t ↦ (γ i t, 1)) (fun j t ↦ (1, η j t))
    let r : R₁ ⊕ R₂ → ℝ → Kₚ := fun i t ↦ (eK).symm (r₀ i t)
    let hr : ∀ i, r i 0 = 1 := by
      rintro (i | j)
      · have h : r₀ (.inl i) 0 = (1 : K × L) := Prod.ext (hγ₀ i) rfl
        exact (congrArg (eK).symm h).trans (map_one (eK).symm)
      · have h : r₀ (.inr j) 0 = (1 : K × L) := Prod.ext rfl (hη₀ j)
        exact (congrArg (eK).symm h).trans (map_one (eK).symm)
    ∃ (w : W[Aₚ, Kₚ] ≃* P.weylGroup) (v : R → N[Aₚ, Kₚ]),
      (∀ k, (v k).val = (r (e.symm k) (Real.pi / 2)).val) ∧
      (∀ k, w (QuotientGroup.mk (v k)) = weylGroup.ofIdx P k) ∧
      ∀ b : P.Base, SphericalPetiteClassification (I := IP) P b Aₚ Kₚ
        (fun k ↦ rootCompactGenerator (I := IP) (r (e.symm k)) (hr (e.symm k))) w := by
  intro r₀ r hr
  obtain ⟨b, hb₁, hb₂⟩ := exists_product_rootSystem_base P P₁ P₂ b₁ b₂ e d c hr₁ hr₂ hc₁ hc₂
  obtain ⟨ha₁, ha₂, hx₁, hx₂, hEmpty⟩ :=
    product_rootSystem_adjacency_and_no_embeddedG2 P P₁ P₂ e d c hr₁ hr₂ hc₁ hc₂ hp
  letI := hEmpty
  obtain ⟨u, hu₁, hu₂⟩ := exists_product_rootSystem_weylEquiv P P₁ P₂ e d c hr₁ hr₂ hc₁ hc₂ hp
  let w := ((q).trans (w₁.prodCongr w₂)).trans u.symm
  have hwL (i : R₁) : (q) (w.symm (weylGroup.ofIdx P (e (.inl i)))) =
      (w₁.symm (weylGroup.ofIdx P₁ i), 1) := by
    change (q) ((q).symm ((w₁.prodCongr w₂).symm (u (weylGroup.ofIdx P (e (.inl i)))))) = _
    rw [MulEquiv.apply_symm_apply, hu₁]
    change (w₁.symm (weylGroup.ofIdx P₁ i), w₂.symm 1) = _
    rw [map_one]
  have hwR (j : R₂) : (q) (w.symm (weylGroup.ofIdx P (e (.inr j)))) =
      (1, w₂.symm (weylGroup.ofIdx P₂ j)) := by
    change (q) ((q).symm ((w₁.prodCongr w₂).symm (u (weylGroup.ofIdx P (e (.inr j)))))) = _
    rw [MulEquiv.apply_symm_apply, hu₂]
    change (w₁.symm 1, w₂.symm (weylGroup.ofIdx P₂ j)) = _
    rw [map_one]
  have hclass : SphericalPetiteClassification (I := IP) P b Aₚ Kₚ
      (fun k ↦ rootCompactGenerator (I := IP) (r k) (hr k)) w :=
    sphericalPetiteClassification_prod (I := I) (J := J) (IP := IP) A K B L P b P₁ b₁ P₂ b₂
      heK heKi γ η hγ hη hγ₀ hη₀ w w₁ w₂ h₁ h₂ e hb₁ hb₂ ha₁ ha₂ hx₁ hx₂ hwL hwR
  let n := productCompactNormalizerEquiv A K B L
  let z : R₁ ⊕ R₂ → N[A, K] × N[B, L] :=
    Sum.elim (fun i ↦ (v₁ i, 1)) (fun j ↦ (1, v₂ j))
  let v (k : R₁ ⊕ R₂) := n.symm (z k)
  have hz (k) : n (v k) = z k := n.apply_symm_apply _
  have hval (k) : ((z k).1.val, (z k).2.val) = (v k).val := by
    rw [← hz]
    exact productCompactNormalizerEquiv_val A K B L (v k)
  have hclasses (k) : (q) (QuotientGroup.mk (v k)) =
      (QuotientGroup.mk (z k).1, QuotientGroup.mk (z k).2) := by
    rw [productCompactNormalizerQuotientEquiv_mk]
    change (QuotientGroup.mk (n (v k)).1, QuotientGroup.mk (n (v k)).2) = _
    rw [hz]
  have hquarters : ∀ k, (v k).val = (r k (Real.pi / 2)).val := by
    rintro (i | j)
    · exact (hval (.inl i)).symm.trans (Prod.ext (hv₁ i) rfl)
    · exact (hval (.inr j)).symm.trans (Prod.ext rfl (hv₂ j))
  have hreflect (k) : w (QuotientGroup.mk (v k)) = weylGroup.ofIdx P (e k) := by
    have hm : (q) (QuotientGroup.mk (v k)) = (q) (w.symm (weylGroup.ofIdx P (e k))) := by
      rw [hclasses]
      rcases k with i | j
      · rw [hwL, ← hw₁ i, MulEquiv.symm_apply_apply] <;> rfl
      · rw [hwR, ← hw₂ j, MulEquiv.symm_apply_apply] <;> rfl
    exact (congrArg w ((q).injective hm)).trans (w.apply_symm_apply _)
  refine ⟨w, fun k ↦ v (e.symm k), fun k ↦ hquarters (e.symm k),
    fun k ↦ (hreflect (e.symm k)).trans (congrArg (weylGroup.ofIdx P) (e.apply_symm_apply k)), ?_⟩
  intro b'
  apply (sphericalPetiteClassification_reindex_iff (I := IP) P b' Aₚ Kₚ
    (fun k ↦ rootCompactGenerator (I := IP) (r k) (hr k)) w e.symm e.symm.surjective).mpr
  constructor
  · intro σ hσ
    exact (hclass.1 σ hσ).trans (isPetiteWeylRepresentation_base_iff P b b' _)
  · intro τ hs hi hτ
    obtain ⟨hI, hP⟩ := hclass.2 τ hs hi hτ
    exact ⟨hI, (isPetiteWeylRepresentation_base_iff P b b' _).mp hP⟩

end Product

end Langlands.RealCoveringGroups

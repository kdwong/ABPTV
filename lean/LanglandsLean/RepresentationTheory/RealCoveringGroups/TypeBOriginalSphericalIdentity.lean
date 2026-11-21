import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalProjectedRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRotationIdentityComponent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBCompactPetiteFromCurves
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieGroupImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSphericalPetiteTransport
import LanglandsLean.AlgebraicGroups.RootData.RecognizeTypeBRootSet

/-! # Spherical petite multiplicities of the original type B compact identity component -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieAlgebra.Orthogonal LieModule
open Matrix Representation
open Langlands.AlgebraicGeometry Langlands.Tori Langlands.RootData
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure LieRing.ofAssociativeRing
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

local notation "R₀" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Iₐ" G:arg => 𝓘(ℝ, E G)
local notation "Lie[" G "]" => GroupLieAlgebra (Iₐ G) (Sℝ ⟶ Grp.X G)
local notation "𝔬[" I "]" => LieSubalgebra.toSubmodule (so I ℝ)

local instance typeBSphericalIdentityModule (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Module ℝ X := Module.restrictScalars ℝ ℂ X
local instance typeBSphericalIdentityTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X

set_option quotPrecheck false in
private abbrev sphericalPetiteAssertions
    {G V Rts X Y Idx : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype Rts] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (Q : RootPairing Rts ℝ X Y) [Q.IsRootSystem] [Q.IsCrystallographic] [Q.IsReduced]
    (b : Q.Base) (B L : Subgroup G) [TopologicalSpace L] [ChartedSpace V L]
    [LieGroup 𝓘(ℝ, V) ∞ L] [CompactSpace L] (Z : Idx → GroupLieAlgebra 𝓘(ℝ, V) L)
    (w : let N := L ⊓ Subgroup.normalizer (B : Set G); N ⧸ B.subgroupOf N ≃* Q.weylGroup) :
    Prop :=
  let N := L ⊓ Subgroup.normalizer (B : Set G)
  let W := N ⧸ B.subgroupOf N
  let δ := Representation.trivial ℂ ↥(B ⊓ L) ℂ
  let hδ := trivial_comp_cartan_inclusion B L
  (∀ (σ : FDRep ℂ W) (hσ : Representation.IsIrreducible σ.ρ),
    weylTypeMk B L σ hσ ∈ petiteWeylConstituents B L Z δ hδ ↔
      IsPetiteWeylRepresentation Q b (σ.ρ.comp w.symm.toMonoidHom)) ∧
  ∀ (tau : FDRep ℂ L)
    (hsmooth : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, V)) inferInstance tau.ρ)
    (hirr : Representation.IsIrreducible tau.ρ),
    compactTypeMk tau hsmooth hirr ∈ petiteCompactTypes B L Z δ →
    let mult := compactMultiplicityRepresentation («μ» := tau.ρ) hδ
    Representation.IsIrreducible mult ∧
      IsPetiteWeylRepresentation Q b (mult.comp w.symm.toMonoidHom)

variable (G : Grp (Over (Spec R₀))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local instance typeBSphericalIdentityTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞
local instance typeBSphericalIdentityFinite : FiniteDimensional ℝ Lie[G] :=
  inferInstanceAs (FiniteDimensional ℝ (E G))

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 15000000 in
set_option synthInstance.maxHeartbeats 165000 in
/-- The spherical type B classification uses the identification
of the compact Weyl quotient specified by the prescribed quarter
turns, which represent the corresponding root reflections.

Blueprint: unitary_shimura.orthogonal_compact_spherical_classification
-/
theorem exists_typeBOriginalIdentity_sphericalPetite_with_quarter_turns
    [IsKilling ℝ Lie[G]] (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ) (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (cartanFixedSubgroup θ)] [LieGroup 𝓘(ℝ, V) ∞ (cartanFixedSubgroup θ)]
    [CompactSpace (cartanFixedSubgroup θ)]
    (hK : ContMDiff 𝓘(ℝ, V) (Iₐ G) ∞ (cartanFixedSubgroup θ).subtype)
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R₀))))
    {n : ℕ} (e₀ : typeB (Fin (n + 2)) ℝ ≃ₗ⁅ℝ⁆ Lie[G]) :
    let T := (P : Grp (Over (Spec R₀)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let jT : (Sℝ ⟶ T.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
    let K := cartanFixedSubgroup θ
    let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, V) ∞
    let : LocallyConnectedSpace K := ChartedSpace.locallyConnectedSpace V K
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let K₀ := Subgroup.connectedComponentOfOne K
    let A := subgroupSchemePoints G P Sℝ
    let B := A.comap C.subtype
    ∀ (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]],
      (LieGroups.homLieDifferential (I := Iₐ T) (J := Iₐ G) jT).toLinearMap.range = a.toSubmodule →
      (∀ X : a, mulAutDifferential θ hs hi (X : Lie[G]) = -(X : Lie[G])) →
      ∀ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]),
        (∀ α, IsNormalizedRootHom (IG := Iₐ G) (IC := 𝓘(ℝ, V)) a K.subtype θ hs hi α (φ α)) →
        ∀ (rot : a.root → ℝ → K),
          (∀ α, IsNormalizedRootRotation (IG := Iₐ G) (IK := 𝓘(ℝ, V)) K.subtype (φ α) (rot α)) →
          ∃ j : K₀ →* C,
            let L := j.range
            let N := L ⊓ Subgroup.normalizer (B : Set C)
            let W := N ⧸ B.subgroupOf N
            let Q := IsKilling.rootSystem a
            ∃ s : ChartedSpace V L,
              let := s
              (∀ k : K₀, (j k).val = k.val.val) ∧
              ∃ (hL : LieGroup 𝓘(ℝ, V) ∞ L) (hcL : CompactSpace L),
                let := hL
                let := hcL
                ∃ (curves : a.root → ℝ → L) (hzero : ∀ α, curves α 0 = 1)
                  (b : Q.Base) (w : W ≃* Q.weylGroup),
                  (∀ α t, (curves α t).val.val = (rot α t).val) ∧
                  (∃ r : a.root → N,
                    (∀ α, (r α).val.val = (rot α (Real.pi / 2)).val) ∧
                    ∀ α, w (QuotientGroup.mk (r α)) = RootPairing.weylGroup.ofIdx Q α) ∧
                  let Z : a.root → GroupLieAlgebra 𝓘(ℝ, V) L :=
                    fun α ↦ rootCompactGenerator (I := 𝓘(ℝ, V)) (curves α) (hzero α)
                  sphericalPetiteAssertions Q b B L Z w := by
  classical
  intro T _ _ _ jT K _ _ C K₀ A B a _ _ ht ha φ hφ rot hr
  let J := Fin (n + 2)
  let U := Unit ⊕ J
  let Iₒ := ModelWithCorners.prod 𝓘(ℝ, ↥𝔬[U]) 𝓘(ℝ, ↥𝔬[J])
  let : IsKilling ℝ (typeB J ℝ) := isKilling_of_equiv e₀.symm
  let : CompleteSpace (E G) := FiniteDimensional.complete ℝ _
  let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
  let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
  let : Fact (IsOpen (K₀ : Set K)) := ⟨isOpen_connectedComponent⟩
  let : CompactSpace K₀ := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  let O : TopologicalSpace.Opens (Sℝ ⟶ G.X) := ⟨(C : Set _), isOpen_connectedComponent⟩
  have hC : IsLocalDiffeomorph (Iₐ G) (Iₐ G) ∞ (C.subtype : C → (Sℝ ⟶ G.X)) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := O)
  have hCs : Function.Surjective
      (LieGroups.homLieDifferential (I := Iₐ G) (J := Iₐ G) C.subtype) :=
    (hC.mfderivToContinuousLinearEquiv (by simp) 1).surjective
  obtain ⟨f, hf, D, x, u, hform, hd, hDθ, hx, hu⟩ :=
    exists_typeBMatrixHom_on_originalIdentityComponent G ϑ hϑ θ hθ hc hs hi
      (Nat.succ_pos (n + 1)) e₀ a ha
  obtain ⟨j, c, hj₁, hj₂, hj, hcl, hcs, hck, hblock, hmem, hdir, _, _⟩ :=
    exists_typeBCompactWeylEquiv_on_originalIdentityComponent G θ hs hi hK P hP hT
      (Nat.succ_pos (n + 1)) a ht f hf D x hform hd hDθ hx
  obtain ⟨s, hLs, hLc, e, c', he, hes, _, hec, hcs', hcl', hck'⟩ :=
    exists_compactProjection_on_range j hj₂.continuous hj₁ c hcs hcl hck
  let := s
  let := hLs
  let := hLc
  let L := j.range
  let : Finite ↥(A ⊓ K) := (compact_inter_original_splitTorus_finite_and_sq_eq_one G P hP hT K).1
  have hjL (y : L) : y.val.val ∈ K := by
    obtain ⟨z, hz⟩ := y.property
    rw [← hz, hj z]
    exact z.val.property
  let F : ↥(B ⊓ L) → ↥(A ⊓ K) := fun y ↦ ⟨y.val.val, y.property.1,
    hjL ⟨y.val, y.property.2⟩⟩
  let : Finite ↥(B ⊓ L) := Finite.of_injective F
    (fun y z h ↦ Subtype.ext (Subtype.ext (congrArg (fun m : ↥(A ⊓ K) ↦ m.val) h)))
  choose rot₀ hrot₀ hrot using fun α ↦ (hr α).exists_identityComponent
  let curves (α : a.root) (t : ℝ) : L := e (rot₀ α t)
  have hzero (α : a.root) : curves α 0 = 1 := by simp [curves, (hrot α).2.1]
  have hcurvesSmooth (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ (curves α) := hes.comp (hrot α).1
  let projected (α : a.root) (t : ℝ) := c (rot₀ α t)
  have hprojectedZero (α : a.root) : projected α 0 = 1 := by
    simp [projected, (hrot α).2.1]
  have hg (α : a.root) (t : ℝ) : (j (rot₀ α t)).val = (rot α t).val := by
    rw [hj, hrot₀]
  let q₀ : Fin 2 ⊕ Fin n ≃ J := finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))
  have hblocks (α : a.root) (t : ℝ) :
      (f (j (rot₀ α t)) : Matrix (U ⊕ J) (U ⊕ J) ℝ) =
        orthogonalProductBlockMatrix (projected α t) := hblock (rot₀ α t)
  have hcurves := fun α ↦ (hr α).typeB_compactCurve_eq_standard a θ hs hi ha α (hφ α)
    D hDθ x hx u hu q₀ C.subtype hC.contMDiff Subtype.val_injective hCs f hf hd
    (j ∘ rot₀ α) (hg α) (projected α) (hblocks α)
  obtain ⟨p, p', q, hl, hshort⟩ := exists_typeB_referenceCompactCurves K.subtype a θ hs hi ha
    φ hφ rot hr D hDθ x hx u hu q₀ C.subtype hC.contMDiff Subtype.val_injective hCs f hf hd
    (fun α ↦ j ∘ rot₀ α) hg projected hblocks
  let Q := IsKilling.rootSystem a
  obtain ⟨b₀, hb₀, hroots⟩ := exists_rootSetB_of_typeB_pairedRootWeights a x u hu
  obtain ⟨b, idx, hCartan, hroot⟩ := exists_based_hasCartanType_B_of_rootSetB Q
    (Nat.succ_pos (n + 1)) b₀ hroots
  obtain ⟨hforward, hreverse⟩ := typeB_compactSpherical_petite_iff_and_individual_of_curves
    Q b b₀ hroots idx hCartan hroot projected hprojectedZero hcurves p p' q hl hshort
  let Z (α : a.root) := rootCompactGenerator (I := 𝓘(ℝ, V)) (curves α) (hzero α)
  have hZ (α : a.root) : LieGroups.homLieDifferential (I := 𝓘(ℝ, V)) (J := Iₒ) c' (Z α) =
      rootCompactGenerator (I := Iₒ) (projected α) (hprojectedZero α) := by
    have h := rootCompactGenerator_comp_monoidHom c' hcl'.contMDiff (curves α) (hcurvesSmooth α) (hzero α)
    have hh : c' ∘ curves α = projected α := funext (fun t ↦ hec (rot₀ α t))
    rw [rootCompactGenerator_eq_mfderiv, hh] at h
    exact h.symm
  have hZf : (fun α ↦ LieGroups.homLieDifferential (I := 𝓘(ℝ, V)) (J := Iₒ) c' (Z α)) =
      fun α ↦ rootCompactGenerator (I := Iₒ) (projected α) (hprojectedZero α) := funext hZ
  have hblock' (y : L) : (f y.val : Matrix (U ⊕ J) (U ⊕ J) ℝ) =
      orthogonalProductBlockMatrix (c' y) := by
    obtain ⟨k, rfl⟩ := e.surjective y
    rw [he, hec]
    exact hblock k
  let v := (typeB_splitWeylEquiv (J := J)).trans (signedPermutationWeylEquiv_of_rootSetB Q b₀ hroots)
  obtain ⟨w, hw, hclasses, hmultiplicity⟩ :=
    exists_orthogonalSphericalPetite_eq_and_individual_of_comparison
      (I := 𝓘(ℝ, V)) (I₀ := Iₒ) Q b B L
      Function.Embedding.inr f hmem hdir c' hcs' hcl' hck' hblock'
      (orthogonalProductSplitWeylAction Function.Embedding.inr)
      typeB_splitWeylAction_mem_ker_iff_cartan v Z
      (fun τ hτ hi hl hn ↦ hforward τ hτ hi (by rw [hZf] at hl; exact hl) hn)
      (fun X _ _ ρ hi hp ↦ by
        let := hi
        rw [hZf]
        exact (hreverse X ρ).mp hp)
  let N := L ⊓ Subgroup.normalizer (B : Set C)
  let qW := w.trans (typeB_splitWeylEquiv (J := J))
  have hqW (g : N) (z : orthogonalProductSplitNormalizer (Function.Embedding.inr : J ↪ U))
      (k : K₀) (hjk : j k = g.val) (hck : c k = z.val) :
      qW (QuotientGroup.mk g) = orthogonalProductSplitWeylAction Function.Embedding.inr z := by
    have ht : c' (⟨g.val, g.property.1⟩ : L) = z.val := by
      have heq : e k = (⟨g.val, g.property.1⟩ : L) := Subtype.ext ((he k).trans hjk)
      rw [← heq, hec, hck]
    rw [MulEquiv.trans_apply, hw g z ht]
    rfl
  let kq (α : a.root) := rot₀ α (Real.pi / 2)
  obtain ⟨r, hrval, hreflect⟩ :=
    exists_typeB_prescribedQuarter_reflection_of_projection (n := n + 1)
      K.subtype a θ hs hi ha φ hφ rot hr
      D x hx C.subtype hC.contMDiff Subtype.val_injective hCs f hf hd B hmem hdir j c hblock
      kq (fun α ↦ hg α (Real.pi / 2)) qW hqW b₀ hb₀ hroots
  have hcurve (α : a.root) (t : ℝ) : (curves α t).val.val = (rot α t).val :=
    (congrArg Subtype.val (he (rot₀ α t))).trans (hg α t)
  set_option backward.isDefEq.respectTransparency true in
    refine ⟨j, s, hj, hLs, hLc, curves, hzero, b, w.trans v, hcurve, ?_, ?_⟩
  · refine ⟨r, ?_, ?_⟩
    · intro α
      have hh : (r α).val.val = (j (kq α)).val :=
        congrArg (fun x : C ↦ x.val) (hrval α)
      exact hh.trans (hg α (Real.pi / 2))
    · intro α
      have h := hreflect α
      change (w.trans v) (QuotientGroup.mk (r α)) = RootPairing.weylGroup.ofIdx Q α at h
      exact h
  · exact ⟨hclasses, hmultiplicity⟩

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 165000 in
/-- For the original split type B group of rank at least two, the
literal compact identity component in the real identity component
gives the spherical petite Weyl classes and the individual irreducible
petite multiplicities for the prescribed root rotations.

Blueprint: unitary_shimura.orthogonal_compact_spherical_classification
-/
theorem exists_typeBOriginalIdentity_sphericalPetite_iff_and_individual
    [IsKilling ℝ Lie[G]] (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ) (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (cartanFixedSubgroup θ)] [LieGroup 𝓘(ℝ, V) ∞ (cartanFixedSubgroup θ)]
    [CompactSpace (cartanFixedSubgroup θ)]
    (hK : ContMDiff 𝓘(ℝ, V) (Iₐ G) ∞ (cartanFixedSubgroup θ).subtype)
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R₀))))
    {n : ℕ} (e₀ : typeB (Fin (n + 2)) ℝ ≃ₗ⁅ℝ⁆ Lie[G]) :
    let T := (P : Grp (Over (Spec R₀)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let jT : (Sℝ ⟶ T.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
    let K := cartanFixedSubgroup θ
    let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, V) ∞
    let : LocallyConnectedSpace K := ChartedSpace.locallyConnectedSpace V K
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let K₀ := Subgroup.connectedComponentOfOne K
    let A := subgroupSchemePoints G P Sℝ
    let B := A.comap C.subtype
    ∀ (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]],
      (LieGroups.homLieDifferential (I := Iₐ T) (J := Iₐ G) jT).toLinearMap.range = a.toSubmodule →
      (∀ X : a, mulAutDifferential θ hs hi (X : Lie[G]) = -(X : Lie[G])) →
      ∀ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]),
        (∀ α, IsNormalizedRootHom (IG := Iₐ G) (IC := 𝓘(ℝ, V)) a K.subtype θ hs hi α (φ α)) →
        ∀ (rot : a.root → ℝ → K),
          (∀ α, IsNormalizedRootRotation (IG := Iₐ G) (IK := 𝓘(ℝ, V)) K.subtype (φ α) (rot α)) →
          ∃ j : K₀ →* C,
            let L := j.range
            let N := L ⊓ Subgroup.normalizer (B : Set C)
            let W := N ⧸ B.subgroupOf N
            let Q := IsKilling.rootSystem a
            ∃ s : ChartedSpace V L,
              let := s
              (∀ k : K₀, (j k).val = k.val.val) ∧
              ∃ (hL : LieGroup 𝓘(ℝ, V) ∞ L) (hcL : CompactSpace L),
                let := hL
                let := hcL
                ∃ (curves : a.root → ℝ → L) (hzero : ∀ α, curves α 0 = 1)
                  (b : Q.Base) (w : W ≃* Q.weylGroup),
                  (∀ α t, (curves α t).val.val = (rot α t).val) ∧
                  let Z : a.root → GroupLieAlgebra 𝓘(ℝ, V) L :=
                    fun α ↦ rootCompactGenerator (I := 𝓘(ℝ, V)) (curves α) (hzero α)
                  sphericalPetiteAssertions Q b B L Z w := by
  intro T _ _ _ jT K _ _ C K₀ A B a _ _ ht ha φ hφ rot hr
  obtain ⟨j, s, hj, hL, hcL, curves, hzero, b, w, hcurves, _, hclass⟩ :=
    exists_typeBOriginalIdentity_sphericalPetite_with_quarter_turns G ϑ hϑ θ hθ hc hs hi hK
      P hP hT e₀ a ht ha φ hφ rot hr
  exact ⟨j, s, hj, hL, hcL, curves, hzero, b, w, hcurves, hclass⟩

end Langlands.RealCoveringGroups

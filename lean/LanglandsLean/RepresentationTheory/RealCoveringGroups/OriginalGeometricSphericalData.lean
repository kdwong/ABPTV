import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricBorelPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelSphericalPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPositiveRegularDirection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitTorusPositiveCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAlgebraicFiniteCommonCover

/-!
# Simultaneous original geometric spherical data

The original compact charts, Cartan, normalized roots and rotations give
one original geometric Borel family. Its section, projection, finite
retraction, logarithm and global factors are retained throughout the
Cartan differential, positive-direction and restriction conclusions.

`Multiplicative V` denotes the additive original torus tangent coordinates.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti Topology
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure
  originalAlgebraicCoverTopologicalGroup
  cartanMatrixCompleteSpace cartanMatrixUnitsChartedSpace

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)
local notation "SL₂" => RealCoveringGroup.RealSL 2
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)

private theorem originalSpherical_lower_root
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (a : LieSubalgebra ℝ L) [LieRing.IsNilpotent a]
    (θ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ X : a, θ (X : L) = -(X : L))
    (α : a → ℝ) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hE : φ sl2E ∈ weightSpace L α)
    (hθ : ∀ X, φ (sl2NegativeTranspose X) = θ (φ X)) :
    φ sl2F ∈ rootSpace a (-α) := by
  have hF : φ sl2F = -θ (φ sl2E) := by
    have h := hθ sl2E
    rw [sl2NegativeTranspose_E, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  apply weightSpace_le_genWeightSpace L (-α)
  apply (mem_weightSpace (M := L) _ _).mpr
  intro X
  have he := (mem_weightSpace (M := L) _ _).mp hE X
  change ⁅(X : L), φ sl2E⁆ = α X • φ sl2E at he
  change ⁅(X : L), φ sl2F⁆ = (-α) X • φ sl2F
  calc
    ⁅(X : L), φ sl2F⁆ = -θ ⁅-(X : L), φ sl2E⁆ := by
      rw [hF, lie_neg, θ.map_lie, map_neg, ha, neg_neg]
    _ = -θ ((-α X) • φ sl2E) := by rw [neg_lie, he, neg_smul]
    _ = (-α) X • φ sl2F := by rw [map_smul, hF, smul_neg]; rfl

set_option Elab.async false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 9000000 in
/-- Only the original geometric maximal split torus, geometric Borel,
Cartan involution and compact real form are assumed. All compact and
Borel Lie structures, normalized roots, original inducing maps, full
Cartan logarithm differentials and parameter-uniform restriction
properties are constructed for the same original geometric family.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_geometric_spherical_data :
    ∀ (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (T B : Subobject G) (hT : IsGeometricMaximalTorus ℝ ℂ G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B) (hTB : T ≤ B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hA : borelThetaIntersection θ (subgroupSchemePoints G B pt) =
      subgroupSchemePoints G T pt),
    let A := (T : Grp (Over S))
    let C := (B : Grp (Over S))
    let Q := subgroupSchemePoints G B pt
    let K := cartanFixedSubgroup θ
    let M := compactCartanIntersection θ Q
    let : Group M := inferInstanceAs (Group (compactCartanIntersection θ Q))
    let restrictToM : Representation ℂ K ℂ → Representation ℂ M ℂ := fun mu ↦
      mu.comp (Subgroup.inclusion
        ((compactCartanIntersection_eq θ Q).le.trans inf_le_right) : M →* K)
    let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    ∃ (nK : ℕ) (cK : ChartedSpace (Fin nK → ℝ) K),
      let := cK
      ∃ hLK : LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ K,
        let := hLK
        ∃ hcompact : CompactSpace K,
          let := hcompact
          ∃ (nB : ℕ) (cB : ChartedSpace (Fin nB → ℝ) Q),
            let := cB
            ∃ hLB : LieGroup 𝓘(ℝ, Fin nB → ℝ) ∞ Q,
              let := hLB
              ∃ (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
                (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
                (hK : ContMDiff 𝓘(ℝ, Fin nK → ℝ) (Chart G) ∞ K.subtype)
                (a : LieSubalgebra ℝ (Tangent G)) (hCartan : a.IsCartanSubalgebra),
                let := hCartan
                ∃ htri : IsTriangularizable ℝ a (Tangent G),
                  let := htri
                  ∃ (eT : Tangent A ≃ₗ[ℝ] a)
                    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G)
                    (rot : a.root → ℝ → K) (f : a.root → SL₂ →* (pt ⟶ G.X)),
                    (let j : (pt ⟶ A.X) →* (pt ⟶ G.X) :=
                      ((yonedaGrp.map T.arrow).app (op pt)).hom
                      ∀ X, (eT X : Tangent G) = LieGroups.homLieDifferential
                        (I := Chart A) (J := Chart G) j X) ∧
                    Function.Involutive θ ∧
                    (∀ X : a, mulAutDifferential θ hs hi (X : Tangent G) = -(X : Tangent G)) ∧
                    (∀ X Y : a, ⁅(X : Tangent G), (Y : Tangent G)⁆ = 0) ∧
                    (∀ α, IsNormalizedRootHom (IG := Chart G) (IC := 𝓘(ℝ, Fin nK → ℝ))
                      a K.subtype θ hs hi α (φ α)) ∧
                    (∀ α, IsNormalizedRootRotation (IG := Chart G)
                      (IK := 𝓘(ℝ, Fin nK → ℝ)) K.subtype (φ α) (rot α)) ∧
                    (∀ α, ContMDiff I₂ (Chart G) ∞ (f α)) ∧
                    (∀ α (X : GroupLieAlgebra I₂ SL₂),
                      mfderiv I₂ (Chart G) (f α) 1 X = φ α (sl2TangentLieEquiv X)) ∧
                    ∃ nR : ℕ,
                      let : CompleteSpace (Matrix (Fin nR) (Fin nR) ℝ) :=
                        cartanMatrixCompleteSpace
                      let : ChartedSpace (Matrix (Fin nR) (Fin nR) ℝ)
                          (Matrix (Fin nR) (Fin nR) ℝ)ˣ := cartanMatrixUnitsChartedSpace
                    ∃ R : (pt ⟶ G.X) →* (Matrix (Fin nR) (Fin nR) ℝ)ˣ,
                      ContMDiff (Chart G) 𝓘(ℝ, Matrix (Fin nR) (Fin nR) ℝ) ∞ R ∧
                      Function.Injective R ∧
                      (∀ g, (R (θ g) : Matrix (Fin nR) (Fin nR) ℝ) =
                        (↑((R g)⁻¹) : Matrix (Fin nR) (Fin nR) ℝ)ᵀ) ∧
                    ∃ (H : a) (s : A ⟶ C) (p : C ⟶ A),
                      (∀ X : Tangent G, ⁅(H : Tangent G), X⁆ = 0 ↔ X ∈ a) ∧
                      (∀ α : a.root, α.1 H ≠ 0) ∧
                      s ≫ B.arrow = T.arrow ∧ s ≫ p = 𝟙 A ∧
                      let i : (pt ⟶ C.X) →* (pt ⟶ G.X) :=
                        ((yonedaGrp.map B.arrow).app (op pt)).hom
                      let j : (pt ⟶ A.X) →* (pt ⟶ G.X) :=
                        ((yonedaGrp.map T.arrow).app (op pt)).hom
                      let cT := LieGroups.lieAlgebraModelEquiv (I := Chart A) (G := pt ⟶ A.X)
                      ∃ (m : Q →* M) (logA : Q →* Multiplicative (Model A))
                        (c₀ : a ≃ₗ[ℝ] Model A) (positive : Multiplicative (Model A) →* (pt ⟶ G.X)),
                        Continuous m ∧
                        ContMDiff 𝓘(ℝ, Fin nB → ℝ) 𝓘(ℝ, Model A) ∞
                          (fun b ↦ (logA b).toAdd) ∧
                        (∀ b : Q, (b : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne
                          (pt ⟶ G.X) → (m b : pt ⟶ G.X) ∈
                            Subgroup.connectedComponentOfOne (pt ⟶ G.X)) ∧
                        (∀ x : M, m (Subgroup.inclusion
                          ((compactCartanIntersection_eq θ Q).le.trans inf_le_left) x) = x) ∧
                        ContractibleSpace m.ker ∧ SimplyConnectedSpace m.ker ∧
                        LocallyPathConnectedSpace m.ker ∧ Finite M ∧
                        (∀ x : M, x ^ 2 = 1) ∧
                        (∀ g : pt ⟶ G.X, ∃ x : M, (x : pt ⟶ G.X) ∈ connectedComponent g) ∧
                        (∀ x : pt ⟶ C.X, (m (i.rangeRestrict x) : pt ⟶ G.X) *
                          j (lieGroupExp (I := Chart A)
                            (cT.symm (logA (i.rangeRestrict x)).toAdd)) = j (x ≫ p.hom.hom)) ∧
                        ContMDiff 𝓘(ℝ, Fin nB → ℝ) (Chart G) ∞ Q.subtype ∧
                        (LieGroups.homLieDifferential
                          (I := 𝓘(ℝ, Fin nB → ℝ)) (J := Chart G) Q.subtype).toLinearMap.range =
                            a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
                              (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) ∧
                        (let : IsClosedImmersion B.arrow.hom.hom.left :=
                            isClosedSubgroupScheme_of_geometricBorel G B hB
                          let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
                          let : Smooth C.X.hom :=
                            (smooth_geometricallyConnected_of_geometricBorel G B hB).1
                          (LieGroups.homLieDifferential (I := Chart C) (J := Chart G) i).toLinearMap.range = a.toSubmodule ⊔
                              (⨆ α : {α : a.root // 0 < α.1 H},
                                (rootSpace a (α.1.1 : a → ℝ)).toSubmodule)) ∧
                        (∀ X : Tangent A, (c₀.symm (cT X) : Tangent G) =
                          LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j X) ∧
                        Function.Injective positive ∧
                        (∀ X : Model A, positive (Multiplicative.ofAdd X) =
                          lieGroupExp (I := Chart G) (c₀.symm X : Tangent G)) ∧
                        positive.range ≤ Subgroup.connectedComponentOfOne (pt ⟶ G.X) ∧
                        (∀ (Y : GroupLieAlgebra 𝓘(ℝ, Fin nB → ℝ) Q)
                          (hY : LieGroups.homLieDifferential
                            (I := 𝓘(ℝ, Fin nB → ℝ)) (J := Chart G) Q.subtype Y ∈ a),
                          mfderiv 𝓘(ℝ, Fin nB → ℝ) 𝓘(ℝ, Model A)
                            (fun b ↦ (logA b).toAdd) 1 Y = c₀ ⟨LieGroups.homLieDifferential
                              (I := 𝓘(ℝ, Fin nB → ℝ)) (J := Chart G) Q.subtype Y, hY⟩) ∧
                      ∃ (b : (pt ⟶ G.X) → Q) (k : (pt ⟶ G.X) → K),
                        ContMDiff (Chart G) 𝓘(ℝ, Fin nB → ℝ) ∞ b ∧
                        ContMDiff (Chart G) 𝓘(ℝ, Fin nK → ℝ) ∞ k ∧
                        (∀ g, (b g : pt ⟶ G.X) * (k g : pt ⟶ G.X) = g ∧ m (b g) = 1 ∧
                          (b g : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X)) ∧
                        (∀ x : K, b x = 1 ∧ k x = x) ∧
                        (∀ (mu : Representation ℂ K ℂ),
                          (∀ x : (Subgroup.connectedComponentOfOne (pt ⟶ G.X)).comap K.subtype,
                            mu (x : K) = 1) →
                          ∀ (roots : Finset (Model A →ₗ[ℝ] ℝ)) (ν : Model A →ₗ[ℝ] ℂ),
                            HasSphericalDistinguishedPrincipalSeriesRestriction
                              (EG := Model G) (EK := Fin nK → ℝ) Q K M m logA
                              (restrictToM mu)
                              mu roots ν) ∧
                        ∀ δ : Representation ℂ M ℂ,
                          (∀ x : M, (x : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne
                            (pt ⟶ G.X) → δ x = 1) →
                          ∃ mu : Representation ℂ K ℂ,
                            restrictToM mu = δ ∧
                            (∀ x : (Subgroup.connectedComponentOfOne (pt ⟶ G.X)).comap K.subtype,
                              mu (x : K) = 1) ∧
                            ∀ (roots : Finset (Model A →ₗ[ℝ] ℝ)) (ν : Model A →ₗ[ℝ] ℂ),
                              HasSphericalDistinguishedPrincipalSeriesRestriction
                                (EG := Model G) (EK := Fin nK → ℝ) Q K M m logA δ mu roots ν := by
  intro G _ _ _ T B hT hSplit hB hTB ϑ hϑ θ hreal hc hA
  classical
  let A := (T : Grp (Over S))
  let C := (B : Grp (Over S))
  let Q := subgroupSchemePoints G B pt
  let K := cartanFixedSubgroup θ
  let M := compactCartanIntersection θ Q
  let : Group M := inferInstanceAs (Group (compactCartanIntersection θ Q))
  let restrictToM : Representation ℂ K ℂ → Representation ℂ M ℂ := fun mu ↦
    mu.comp (Subgroup.inclusion
      ((compactCartanIntersection_eq θ Q).le.trans inf_le_right) : M →* K)
  have hBclosed := isClosedSubgroupScheme_of_geometricBorel G B hB
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  let : Smooth C.X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
  let : GeometricallyConnected C.X.hom :=
    (smooth_geometricallyConnected_of_geometricBorel G B hB).2
  let : CompleteSpace (Model G) := FiniteDimensional.complete ℝ (Model G)
  let : CompleteSpace (Model A) := FiniteDimensional.complete ℝ (Model A)
  dsimp only
  obtain ⟨nK, cK, hLK, hcompact, hs, hi, hK, a, hCartan, htri, eT,
      heT, ha, hab, φ, rot, f, χ, coroot, hφ, hrot, hf, hdf, hχ, hχall, hdχ, hcoroot, hdc⟩ :=
    exists_original_splitLinear_root_data G T θ hT hSplit ϑ hϑ hreal hc Q hA
  let := cK
  let := hLK
  let := hcompact
  let := hCartan
  let := htri
  let : IsTopologicalGroup (pt ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, Fin nK → ℝ) ∞
  let : CompleteSpace (Fin nK → ℝ) := FiniteDimensional.complete ℝ (Fin nK → ℝ)
  obtain ⟨nB, cB, hLB, hBs, hBi⟩ :=
    exists_lieGroup_subgroupSchemeRealPoints G B hBclosed inferInstance
  let := cB
  let := hLB
  let : CompleteSpace (Fin nB → ℝ) := FiniteDimensional.complete ℝ (Fin nB → ℝ)
  have hθinv : Function.Involutive θ := by
    intro x
    rw [hreal, hreal, Category.assoc, ← Grp.comp_hom_hom, hϑ,
      Grp.id_hom_hom, Category.comp_id]
  let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
  let i : (pt ⟶ C.X) →* (pt ⟶ G.X) := ((yonedaGrp.map B.arrow).app (op pt)).hom
  have hrange : (LieGroups.homLieDifferential
      (I := Chart A) (J := Chart G) j).toLinearMap.range = a.toSubmodule := by
    ext X
    constructor
    · rintro ⟨Y, rfl⟩
      exact (heT Y) ▸ (eT Y).property
    · intro hX
      obtain ⟨Y, hY⟩ := eT.surjective ⟨X, hX⟩
      exact ⟨Y, (heT Y).symm.trans (congrArg Subtype.val hY)⟩
  have hfn (α : a.root) : f α ≠ 1 := by
    intro hz
    apply (hφ α).2.1
    apply LieHom.ext
    intro Y
    obtain ⟨X, rfl⟩ := sl2TangentLieEquiv.surjective Y
    have hd := hdf α X
    rw [hz] at hd
    change mfderiv I₂ (Chart G) (fun _ : SL₂ ↦ (1 : pt ⟶ G.X)) 1 X = _ at hd
    rw [mfderiv_const] at hd
    exact hd.symm
  have hE (α : a.root) : φ α sl2E ∈ rootSpace a (α.1 : a → ℝ) :=
    weightSpace_le_genWeightSpace (Tangent G) _ (hφ α).2.2.2.1
  have hF (α : a.root) : φ α sl2F ∈ rootSpace a (-(α.1 : a → ℝ)) :=
    originalSpherical_lower_root a (mulAutDifferential θ hs hi) ha (α.1 : a → ℝ)
      (φ α) (hφ α).2.2.2.1 (hφ α).2.2.2.2.2
  obtain ⟨hrad, _, nR, R, hR, hRi, hRθ⟩ :=
    exists_original_algebraic_cartan_realization G ϑ hϑ θ hreal hc
  let : HasCentralRadical ℝ (Tangent G) := hrad
  obtain ⟨H₀, hreg₀, s, p, hsB, hsp, m, logA, hmc, hlogs, hfactor, hmcomp,
      hcomp, hBi', hQimage₀, hret, hcontract, hsim, hlocal, b, k,
      hbs, hks, hbk, honK, hfamily⟩ :=
    exists_geometricBorel_spherical_principalSeries
      (EB := Fin nB → ℝ) (EK := Fin nK → ℝ) B T hB hBclosed hT.1 hSplit hTB
      a hrange f φ hf hfn (fun α X ↦ hdf α X) hE hF ϑ hϑ θ hreal hc hA
  obtain ⟨H, hH, hreg, hsign⟩ := exists_original_positive_regular_direction
    θ hs hi R hR hRi hRθ a ha hab φ rot hφ hrot f hf hdf H₀ hreg₀
  have hQimage : (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, Fin nB → ℝ)) (J := Chart G) Q.subtype).toLinearMap.range =
      a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
        (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) := by
    rw [positiveRootSpaceSum_eq_of_root_signs a H H₀ hsign]
    exact hQimage₀
  have hic : IsClosedEmbedding i :=
    isClosedEmbedding_realPoints_closedImmersion B.arrow.hom.hom
  have his : ContMDiff (Chart C) (Chart G) ∞ i :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _
      (continuous_realPoints_postcomp B.arrow.hom.hom)
  let : ChartedSpace (Fin nB → ℝ) i.range := cB
  let : LieGroup 𝓘(ℝ, Fin nB → ℝ) ∞ i.range := hLB
  have hCi := (smooth_range_subtype_and_mfderiv_range
    𝓘(ℝ, Fin nB → ℝ) i hic his).2
  have hCimage : (LieGroups.homLieDifferential (I := Chart C) (J := Chart G) i).toLinearMap.range = a.toSubmodule ⊔
        (⨆ α : {α : a.root // 0 < α.1 H},
          (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) := hCi.symm.trans hQimage
  obtain ⟨c₀, hc₀, hlogCartan⟩ :=
    exists_geometricBorel_full_cartan_logarithm_differential B T hBclosed hT.1 hSplit
      a hrange θ hA s p hsB hsp m logA hBi' hlogs hfactor
  have hjc : IsClosedEmbedding j :=
    isClosedEmbedding_realPoints_closedImmersion T.arrow.hom.hom
  have hjs : ContMDiff (Chart A) (Chart G) ∞ j :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _
      (continuous_realPoints_postcomp T.arrow.hom.hom)
  obtain ⟨positive, hpositive, hpoint, hexp, hpositive₀⟩ :=
    exists_original_splitTorus_positiveCartan A hSplit j hjc.injective hjs a c₀ hc₀
  obtain ⟨hfinite, hsquare⟩ :=
    compactCartanIntersection_finite_and_sq_eq_one G T hT.1 hSplit θ Q hA
  let : Finite M := hfinite
  obtain ⟨hmeetOld, _⟩ := exists_original_compactCartan_mem_connectedComponent
    G T θ hT hSplit ϑ hϑ hreal hc hs hi a eT heT ha hab
      φ rot hφ hrot f hf hdf χ hχ hχall hdχ
  have hMold : M = K ⊓ subgroupSchemePoints G T pt := by
    change borelThetaIntersection θ Q ⊓ K = _
    rw [hA, inf_comm]
  let eM := MulEquiv.subgroupCongr hMold
  have hmeet (g : pt ⟶ G.X) : ∃ x : M, (x : pt ⟶ G.X) ∈ connectedComponent g := by
    obtain ⟨x, hx⟩ := hmeetOld g
    exact ⟨eM.symm x, hx⟩
  have hrestriction (mu : Representation ℂ K ℂ)
      (hmu : ∀ x : (Subgroup.connectedComponentOfOne (pt ⟶ G.X)).comap K.subtype,
        mu (x : K) = 1) (roots : Finset (Model A →ₗ[ℝ] ℝ)) (ν : Model A →ₗ[ℝ] ℂ) :=
    hasSphericalDistinguishedPrincipalSeriesRestriction_of_cartan_retraction
      Q K M (compactCartanIntersection_eq θ Q) hsquare hmeet m logA hmc hlogs hret hmcomp
        b k (fun g ↦ (hbk g).1) hbs hks mu hmu roots ν
  refine ⟨nK, cK, hLK, hcompact, nB, cB, hLB, hs, hi, hK, a, hCartan, htri,
    eT, φ, rot, f, heT, hθinv, ha, hab, hφ, hrot, hf, hdf,
    nR, R, hR, hRi, hRθ, H, s, p, hH, hreg, hsB, hsp,
    m, logA, c₀, positive, hmc, hlogs, hmcomp, hret, hcontract, hsim, hlocal,
    hfinite, hsquare, hmeet, hfactor, hBi', hQimage, hCimage, hc₀,
    hpositive, hexp, hpositive₀, hlogCartan, b, k, hbs, hks,
    (fun g ↦ ⟨(hbk g).1, (hbk g).2.1, (hbk g).2.2.1⟩), honK, hrestriction, ?_⟩
  intro δ hδ
  obtain ⟨mu, hmuδ, hmu₀⟩ := exists_compactRepresentation_of_trivial_on_ambientIdentityComponent
    K M ((compactCartanIntersection_eq θ Q).le.trans inf_le_right) hmeet δ hδ
  refine ⟨mu, hmuδ, hmu₀, ?_⟩
  intro roots ν
  have h := hrestriction mu hmu₀ roots ν
  rw [hmuδ] at h
  exact h

end Langlands.RealCoveringGroups

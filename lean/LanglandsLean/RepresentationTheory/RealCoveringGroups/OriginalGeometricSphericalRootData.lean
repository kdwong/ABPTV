import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelLogarithmDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PositiveCartanOpenSubgroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricBorelPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelSphericalPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPositiveRegularDirection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAlgebraicFiniteCommonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactRootConjugation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactRankOneIntegral
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineCorootEndpoint

/-!
# One original geometric spherical family with its root rotation data

The original compact charts, Cartan, normalized roots and rotations give
one original geometric Borel family. Its section, projection, finite
retraction, logarithm and global factors are retained throughout the
Cartan differential, positive-direction and restriction conclusions.

`Multiplicative V` denotes the additive original torus tangent coordinates.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-!
## The original positive Cartan homomorphism in its own coordinates

The actual original split-torus exponential and tangent coordinate map
give the original injective positive Cartan homomorphism. Its ambient
formula uses the same original full Cartan coordinate equivalence.

`Multiplicative V` denotes the additive original Cartan coordinate group.
-/

section

open _root_.AlgebraicGeometry CategoryTheory Scheme Topology
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

open scoped RealGroupPoints
attribute [local instance] finiteDimensionalGroupLieAlgebra

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Construct the actual original positive Cartan homomorphism from
the original split torus, retaining its own tangent coordinates, original
ambient exponential identity and actual identity-component membership.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_splitTorus_positiveCartan
    (T : Grp (Over S)) (hT : IsSplitTorus ℝ T)
    [IsAffine T.X.left] [Smooth T.X.hom]
    {EG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [Group G] [TopologicalSpace G] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [T2Space G]
    (j : (pt ⟶ T.X) →* G) (hj : Function.Injective j)
    (hjs : ContMDiff (Chart T) 𝓘(ℝ, EG) ∞ j)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) (c₀ : a ≃ₗ[ℝ] Model T)
    (hc₀ : ∀ X : Tangent T,
      (c₀.symm (LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X) X) :
        GroupLieAlgebra 𝓘(ℝ, EG) G) =
          LieGroups.homLieDifferential (I := Chart T) (J := 𝓘(ℝ, EG)) j X) :
    let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, EG) ∞
    ∃ positive : Multiplicative (Model T) →* G,
      Function.Injective positive ∧
      (∀ X : Model T, positive (Multiplicative.ofAdd X) = j (lieGroupExp (I := Chart T)
        ((LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)).symm X))) ∧
      (∀ X : Model T, positive (Multiplicative.ofAdd X) =
        lieGroupExp (I := 𝓘(ℝ, EG)) (c₀.symm X : GroupLieAlgebra 𝓘(ℝ, EG) G)) ∧
      positive.range ≤ Subgroup.connectedComponentOfOne G := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, EG) ∞
  dsimp only
  let : Smooth (T.X.left ↘ S) := inferInstanceAs (Smooth T.X.hom)
  let : CompleteSpace (Model T) := FiniteDimensional.complete ℝ (Model T)
  let c := LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
  let ex : Multiplicative (Tangent T) →* (pt ⟶ T.X) :=
    { toFun := fun X ↦ lieGroupExp (I := Chart T) X.toAdd
      map_one' := lieGroupExp_zero
      map_mul' := fun X Y ↦ splitTorus_lieGroupExp_add T hT X.toAdd Y.toAdd }
  let v := c.symm.toLinearEquiv.toAddEquiv.toAddMonoidHom.toMultiplicative
  let positive := j.comp (ex.comp v)
  have hinj : Function.Injective positive :=
    hj.comp ((injective_splitTorus_lieGroupExp T hT).comp c.symm.injective)
  have hpoint (X : Model T) : positive (Multiplicative.ofAdd X) =
      j (lieGroupExp (I := Chart T) (c.symm X)) := rfl
  have hexp (X : Model T) : positive (Multiplicative.ofAdd X) =
      lieGroupExp (I := 𝓘(ℝ, EG)) (c₀.symm X : GroupLieAlgebra 𝓘(ℝ, EG) G) := by
    rw [hpoint]
    have hn := lieGroupExp_naturality (I := Chart T) (J := 𝓘(ℝ, EG)) j hjs (c.symm X)
    change j (lieGroupExp (I := Chart T) (c.symm X)) =
      lieGroupExp (I := 𝓘(ℝ, EG))
        (LieGroups.homLieDifferential (I := Chart T) (J := 𝓘(ℝ, EG)) j (c.symm X)) at hn
    have hc := hc₀ (c.symm X)
    change (c₀.symm (c (c.symm X)) : GroupLieAlgebra 𝓘(ℝ, EG) G) = _ at hc
    rw [c.apply_symm_apply] at hc
    exact hn.trans (congrArg (lieGroupExp (I := 𝓘(ℝ, EG)) (G := G)) hc.symm)
  exact ⟨positive, hinj, hpoint, hexp,
    positiveCartan_range_le_connectedComponent 𝓘(ℝ, EG) a c₀ positive hexp⟩

end

open _root_.AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti Topology
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix Matrix.Norms.Operator

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure

attribute [local instance] originalAlgebraicCoverTopologicalGroup
  cartanMatrixCompleteSpace cartanMatrixUnitsChartedSpace

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)
local notation "SL₂" => RealCoveringGroup.RealSL 2
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 9000000 in
/-- Only the original geometric maximal split torus, geometric Borel,
Cartan involution and compact real form are assumed. All compact and
Borel Lie structures, normalized roots, original inducing maps, full
Cartan logarithm differentials and parameter-uniform restriction
properties are constructed for the same original geometric family.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_geometric_spherical_root_data :
    ∀
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (T B : Subobject G) (hT : IsGeometricMaximalTorus ℝ ℂ G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B) (hTB : T ≤ B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hA : borelThetaIntersection θ (subgroupSchemePoints G B pt) =
      subgroupSchemePoints G T pt) ,
    let A := (T : Grp (Over S))
    let C := (B : Grp (Over S))
    let Q := subgroupSchemePoints G B pt
    let K := cartanFixedSubgroup θ
    let M := compactCartanIntersection θ Q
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
                    (∀ α : a.root,
                      rot α Real.pi ∈ Q.comap K.subtype ∧
                      ∀ x : Q.comap K.subtype,
                        (∀ t : ℝ, rot α t * (x : K) = (x : K) * rot α t) ∨
                        (∀ t : ℝ, rot α t * (x : K) = (x : K) * rot α (-t))) ∧
                    Function.Bijective
                      ((mfderiv 𝓘(ℝ, Fin nB → ℝ) (Chart G) Q.subtype 1).coprod
                        (mfderiv 𝓘(ℝ, Fin nK → ℝ) (Chart G) K.subtype 1)) ∧
                    ∃ (nR : ℕ) (R : (pt ⟶ G.X) →* (Matrix (Fin nR) (Fin nR) ℝ)ˣ),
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
                        (∀ («μ» : Representation ℂ K ℂ),
                          (∀ x : (Subgroup.connectedComponentOfOne (pt ⟶ G.X)).comap K.subtype,
                            «μ» (x : K) = 1) →
                          ∀ (roots : Finset (Model A →ₗ[ℝ] ℝ)) (ν : Model A →ₗ[ℝ] ℂ),
                            HasSphericalDistinguishedPrincipalSeriesRestriction
                              (EG := Model G) (EK := Fin nK → ℝ) Q K M m logA
                              («μ».comp (M := M) (Subgroup.inclusion
                                ((compactCartanIntersection_eq θ Q).le.trans inf_le_right) : M →* K))
                              «μ» roots ν) ∧
                        ∀ δ : Representation ℂ M ℂ,
                          (∀ x : M, (x : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne
                            (pt ⟶ G.X) → δ x = 1) →
                          ∃ «μ» : Representation ℂ K ℂ,
                            «μ».comp (M := M) (Subgroup.inclusion
                              ((compactCartanIntersection_eq θ Q).le.trans inf_le_right) : M →* K) = δ ∧
                            (∀ x : (Subgroup.connectedComponentOfOne (pt ⟶ G.X)).comap K.subtype,
                              «μ» (x : K) = 1) ∧
                            ∀ (roots : Finset (Model A →ₗ[ℝ] ℝ)) (ν : Model A →ₗ[ℝ] ℂ),
                              HasSphericalDistinguishedPrincipalSeriesRestriction
                                (EG := Model G) (EK := Fin nK → ℝ) Q K M m logA δ «μ» roots ν := by
  intro G _ _ _ T B hT hSplit hB hTB ϑ hϑ θ hreal hc hA
  classical
  let A := (T : Grp (Over S))
  let C := (B : Grp (Over S))
  let Q := subgroupSchemePoints G B pt
  let K := cartanFixedSubgroup θ
  let M := compactCartanIntersection θ Q
  let : Group M := inferInstanceAs (Group (compactCartanIntersection θ Q))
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
    exact range_eq_cartan_of_linearEquiv _ eT heT
  have hfn (α : a.root) : f α ≠ 1 :=
    sl2Hom_ne_one_of_nonzero_differential (f α) (φ α) (hφ α).2.1 (hdf α)
  have hE (α : a.root) : φ α sl2E ∈ rootSpace a (α.1 : a → ℝ) :=
    weightSpace_le_genWeightSpace (Tangent G) _ (hφ α).2.2.2.1
  have hF (α : a.root) : φ α sl2F ∈ rootSpace a (-(α.1 : a → ℝ)) :=
    mem_rootSpace_sl2F_of_involution a (mulAutDifferential θ hs hi) ha (α.1 : a → ℝ)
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
  have hrootRotation (α : a.root) :
      rot α Real.pi ∈ Q.comap K.subtype ∧
      ∀ x : Q.comap K.subtype,
        (∀ t : ℝ, rot α t * (x : K) = (x : K) * rot α t) ∨
        (∀ t : ℝ, rot α t * (x : K) = (x : K) * rot α (-t)) := by
    constructor
    · change (rot α Real.pi : pt ⟶ G.X) ∈ Q
      have hendpoint : (rot α Real.pi : pt ⟶ G.X) ∈ M := by
        let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
        let : ChartedSpace (Model G) (points ℝ G.X.left ℝ) :=
          realPointsChartedSpace G.X.left
        let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) :=
          realPoints_lieGroup G.X.left
        change K.subtype (rot α Real.pi) ∈ compactCartanIntersection θ Q
        rw [(hrot α).project_pi_eq_map_neg_one hK (f α) (hf α) (hdf α)]
        exact map_neg_one_mem_compactCartanIntersection_of_cocharacter_differential
          G.X.left T (coroot α) θ Q hA.symm hs hi (φ α) (hφ α).2.2.2.2.2
            (f α) (hf α) (hdf α) (hdc α)
      exact ((compactCartanIntersection_eq θ Q).le hendpoint).1
    · intro x
      have hxθ : θ ((x : K) : pt ⟶ G.X) = ((x : K) : pt ⟶ G.X) :=
        x.val.property
      have hxA : ((x : K) : pt ⟶ G.X) ∈ subgroupSchemePoints G T pt := by
        rw [← hA]
        exact ⟨x.property, ⟨((x : K) : pt ⟶ G.X), x.property, hxθ⟩⟩
      obtain ⟨u, hu⟩ := (mem_subgroupSchemePoints_iff G T pt _).mp hxA
      have hxT (v : pt ⟶ A.X) : Commute ((x : K) : pt ⟶ G.X) (j v) := by
        have h : Commute u v := realPoints_mul_comm A hSplit u v
        have hju : j u = ((x : K) : pt ⟶ G.X) := hu
        exact (congrArg (fun y ↦ Commute y (j v)) hju).mp (h.map j)
      exact original_compact_rootRotation_signed_conjugation (Chart G) (Chart A)
        𝓘(ℝ, Fin nK → ℝ) a K.subtype Subtype.val_injective j
          (TauCeti.Lie.contMDiff_of_continuous_monoidHom _
            (continuous_realPoints_postcomp T.arrow.hom.hom)) hrange
          θ hs hi ha α (φ α) (hφ α) (rot α) (hrot α) (x : K) hxθ hxT
  have hsum : Function.Bijective
      ((mfderiv 𝓘(ℝ, Fin nB → ℝ) (Chart G) Q.subtype 1).coprod
        (mfderiv 𝓘(ℝ, Fin nK → ℝ) (Chart G) K.subtype 1)) :=
    bijective_tangent_sum_cartanFixedSubgroup θ hθinv hs hi Q hBi' hK a ha H hreg hQimage
  refine ⟨nK, cK, hLK, hcompact, nB, cB, hLB, hs, hi, hK, a, hCartan, htri,
    eT, φ, rot, f, heT, hθinv, ha, hab, hφ, hrot, hf, hdf, hrootRotation, hsum,
    nR, R, hR, hRi, hRθ, H, s, p, hH, hreg, hsB, hsp,
    m, logA, c₀, positive, hmc, hlogs, hmcomp, hret, hcontract, hsim, hlocal,
    hfinite, hsquare, hmeet, hfactor, hBi', hQimage, hCimage, hc₀,
    hpositive, hexp, hpositive₀, hlogCartan, b, k, hbs, hks,
    (fun g ↦ ⟨(hbk g).1, (hbk g).2.1, (hbk g).2.2.1⟩), honK, hrestriction, ?_⟩
  intro δ hδ
  obtain ⟨«μ», hμδ, hμ₀⟩ := exists_compactRepresentation_of_trivial_on_ambientIdentityComponent
    K M ((compactCartanIntersection_eq θ Q).le.trans inf_le_right) hmeet δ hδ
  refine ⟨«μ», hμδ, hμ₀, ?_⟩
  intro roots ν
  have h := hrestriction «μ» hμ₀ roots ν
  rw [hμδ] at h
  exact h

end Langlands.RealCoveringGroups

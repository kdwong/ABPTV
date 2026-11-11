import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricSphericalRootData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrincipalSeriesSimpleReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.IwasawaInclusionDifferentials
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricBorelPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelSphericalPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPositiveRegularDirection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitTorusPositiveCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAlgebraicFiniteCommonCover

/-!
# Simple reflection for the original geometric spherical family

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
open scoped Classical

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure
attribute [local instance] originalAlgebraicCoverTopologicalGroup

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)
local notation "SL₂" => RealCoveringGroup.RealSL 2
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- Only the original geometric hypotheses are assumed. The same
original family satisfies the simple-reflection unitarity identity
for every full-Cartan complex parameter, including singular values.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_geometric_simple_reflection_unitarity : ∀ 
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
    let monoidK : Monoid K := (Subgroup.toGroup K).toMonoid
    let M := compactCartanIntersection θ Q
    let monoidM : Monoid M := (Subgroup.toGroup M).toMonoid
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
                      (∀ (α : a.root) (hHα : φ α sl2H ∈ a),
                        IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
                          {β : a.root | 0 < β.1 H} α →
                        ∀ ν : Model A →ₗ[ℝ] ℂ,
                          let roots := (Finset.univ.filter
                            (fun β : a.root ↦ 0 < β.1 H)).image
                              (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
                          let Hα := c₀ ⟨φ α sl2H, hHα⟩
                          let αC := (Algebra.linearMap ℝ ℂ).comp
                            ((α.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
                          let P := fun ξ ↦ normalizedPrincipalSeries (Chart G) Q K m logA
                            (Representation.trivial ℂ M ℂ) roots ξ
                          let d := fun ξ ↦ normalizedPrincipalSeriesLieAction (Chart G)
                            Q K m logA (Representation.trivial ℂ M ℂ) roots ξ
                          IsUnitarizableDistinguishedConstituent
                            (K := K) (V := (P ν).toSubmodule) (L := Tangent G) (U := ℂ)
                            (P ν).toRepresentation (d ν)
                            (Representation.trivial ℂ K ℂ) ↔
                          IsUnitarizableDistinguishedConstituent
                            (K := K) (V := (P (ν - ν Hα • αC)).toSubmodule)
                            (L := Tangent G) (U := ℂ)
                            (P (ν - ν Hα • αC)).toRepresentation (d (ν - ν Hα • αC))
                            (Representation.trivial ℂ K ℂ)) ∧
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
                              (@MonoidHom.comp M K (Module.End ℂ ℂ)
                                (Subgroup.toGroup M).toMulOne (Subgroup.toGroup K).toMulOne
                                (inferInstance : MulOne (Module.End ℂ ℂ)) «μ»
                                (Subgroup.inclusion (G := (pt ⟶ G.X)) (H := M) (K := K)
                                ((compactCartanIntersection_eq θ Q).le.trans inf_le_right)))
                              «μ» roots ν) ∧
                        ∀ δ : Representation ℂ M ℂ,
                          (∀ x : M, (x : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne
                            (pt ⟶ G.X) → δ x = 1) →
                          ∃ «μ» : Representation ℂ K ℂ,
                            @MonoidHom.comp M K (Module.End ℂ ℂ)
                                (Subgroup.toGroup M).toMulOne (Subgroup.toGroup K).toMulOne
                                (inferInstance : MulOne (Module.End ℂ ℂ)) «μ»
                                (Subgroup.inclusion (G := (pt ⟶ G.X)) (H := M) (K := K)
                              ((compactCartanIntersection_eq θ Q).le.trans inf_le_right)) = δ ∧
                            (∀ x : (Subgroup.connectedComponentOfOne (pt ⟶ G.X)).comap K.subtype,
                              «μ» (x : K) = 1) ∧
                            ∀ (roots : Finset (Model A →ₗ[ℝ] ℝ)) (ν : Model A →ₗ[ℝ] ℂ),
                              HasSphericalDistinguishedPrincipalSeriesRestriction
                                (EG := Model G) (EK := Fin nK → ℝ) Q K M m logA δ «μ» roots ν := by
  intro G _instAffine _instSmooth _instConnected T B hT hSplit hB hTB ϑ hϑ θ hreal hc hA
  classical
  let A := (T : Grp (Over S))
  let C := (B : Grp (Over S))
  let Q := subgroupSchemePoints G B pt
  let K := cartanFixedSubgroup θ
  let monoidK : Monoid K := (Subgroup.toGroup K).toMonoid
  let M := compactCartanIntersection θ Q
  let monoidM : Monoid M := (Subgroup.toGroup M).toMonoid
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  let : CompleteSpace (Model G) := FiniteDimensional.complete ℝ (Model G)
  let : CompleteSpace (Model A) := FiniteDimensional.complete ℝ (Model A)
  change ∃ nK : ℕ, _
  choose nK cK hLK hcompact nB cB hLB hs hi hK a hCartan htri
      eT φ rot f heT hθinv ha hab hφ hrot hf hdf hrootRotation hsum
      nR R hR hRi hRθ H s p hH hreg hsB hsp
      m logA c₀ positive hmc hlogs hmcomp hret hcontract hsim hlocal
      hfinite hsquare hmeet hfactor hBi hQimage hCimage hc₀
      hpositive hexp hpositive₀ hlogCartan b k hbs hks hbk honK hrestriction hδ using
    exists_original_geometric_spherical_root_data G T B hT hSplit hB hTB
      ϑ hϑ θ hreal hc hA
  let := cK
  let := hLK
  let := hcompact
  let := cB
  let := hLB
  let := hCartan
  let := htri
  let : Finite M := hfinite
  let : HasCentralRadical ℝ (Tangent G) :=
    (exists_original_algebraic_cartan_realization G ϑ hϑ θ hreal hc).1
  have hreflection :
    ∀ (α : a.root) (hHα : φ α sl2H ∈ a),
    IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H} α →
    ∀ ν : Model A →ₗ[ℝ] ℂ,
      let roots := (Finset.univ.filter
        (fun β : a.root ↦ 0 < β.1 H)).image
          (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
      let Hα := c₀ ⟨φ α sl2H, hHα⟩
      let αC := (Algebra.linearMap ℝ ℂ).comp
        ((α.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
      let P := fun ξ ↦ normalizedPrincipalSeries (Chart G) Q K m logA
        (Representation.trivial ℂ M ℂ) roots ξ
      let d := fun ξ ↦ normalizedPrincipalSeriesLieAction (Chart G)
        Q K m logA (Representation.trivial ℂ M ℂ) roots ξ
      IsUnitarizableDistinguishedConstituent
        (K := K) (V := (P ν).toSubmodule) (L := Tangent G) (U := ℂ)
        (P ν).toRepresentation (d ν)
        (Representation.trivial ℂ K ℂ) ↔
      IsUnitarizableDistinguishedConstituent
        (K := K) (V := (P (ν - ν Hα • αC)).toSubmodule)
        (L := Tangent G) (U := ℂ)
        (P (ν - ν Hα • αC)).toRepresentation (d (ν - ν Hα • αC))
        (Representation.trivial ℂ K ℂ) := by
    intro α hHα hSimple ν
    cases Subsingleton.elim ((hφ α).2.2.1) hHα
    set_option backward.isDefEq.respectTransparency true in
      have hNative := original_normalizedPrincipalSeries_simple_reflection_unitarity
          (EG := Model G) (EB := Fin nB → ℝ) (EK := Fin nK → ℝ)
          (G := (pt ⟶ G.X)) (A := Model A)
          Q K M (compactCartanIntersection_eq θ Q) hsquare hBi hK R hR hRi a
          (mulAutDifferential θ hs hi) ha φ (fun β ↦ (hφ β).2.1)
          (fun β ↦ (hφ β).2.2.1) (fun β ↦ (hφ β).2.2.2.1)
          (fun β ↦ (hφ β).2.2.2.2.2) H hreg hQimage hsum.2
          m logA hmc hlogs c₀ hlogCartan b k (fun g ↦ (hbk g).1) hbs hks
          α hSimple (rot α) (hrot α) (hrootRotation α).1 (hrootRotation α).2
          (f α) (hf α) (hdf α) ν
      run_tac do
        Lean.Elab.Tactic.withMainContext do
          let native ← Lean.Meta.getFVarFromUserName `hNative
          (← Lean.Elab.Tactic.getMainGoal).assign native
          Lean.Elab.Tactic.replaceMainGoal []
  exact ⟨nK, cK, hLK, hcompact, nB, cB, hLB, hs, hi, hK, a, hCartan, htri,
    eT, φ, rot, f, heT, hθinv, ha, hab, hφ, hrot, hf, hdf, hrootRotation, hsum,
    nR, R, hR, hRi, hRθ, H, s, p, hH, hreg, hsB, hsp,
    m, logA, c₀, positive, hmc, hlogs, hmcomp, hret, hcontract, hsim, hlocal,
    hfinite, hsquare, hmeet, hfactor, hBi, hQimage, hCimage, hc₀,
    hpositive, hexp, hpositive₀, hlogCartan, (by
      set_option backward.isDefEq.respectTransparency true in
        run_tac do
          Lean.Elab.Tactic.withMainContext do
            let native ← Lean.Meta.getFVarFromUserName `hreflection
            (← Lean.Elab.Tactic.getMainGoal).assign native
            Lean.Elab.Tactic.replaceMainGoal []),
    b, k, hbs, hks, hbk, honK, hrestriction, hδ⟩

end Langlands.RealCoveringGroups

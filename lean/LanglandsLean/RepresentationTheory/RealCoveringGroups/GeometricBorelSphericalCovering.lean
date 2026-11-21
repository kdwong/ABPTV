import Lean
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelSphericalPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSphericalComplementarySeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPrincipalSeriesGlobalFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelInducingFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusProductFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.IwasawaInclusionDifferentials
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanLieComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoverConnectedness

/-!
# The original geometric Borel maps with kernel topology and global factors

The original geometric Borel projection supplies finite and positive
Cartan factors. The Cartan involution negates the torus differential image.
The Borel and compact inclusion differentials are therefore complementary,
and the original real group has smooth Borel and compact factors.

The multiplicative notation on the additive torus tangent coordinates
expresses an additive logarithm as a group homomorphism.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite Topology TauCeti
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped Classical CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness kernelFiniteDimensional

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)
local notation "S₂" => RealCoveringGroup.RealSL 2
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)

local instance geometricBorelSphericalCoverPointTopologicalGroup (A : Grp (Over S)) [IsAffine A.X.left] [Smooth A.X.hom] :
    IsTopologicalGroup (pt ⟶ A.X) := topologicalGroup_of_lieGroup (Chart A) ∞

local instance geometricBorelSphericalCoverAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 4000000 in
/-- The original geometric Borel constructs its distinguished spherical
family and the actual covering-Cartan complementary-series comparison
for those same original maps, uniformly in all parameters. All original
algebraic, component, differential, kernel and global-factor identities
are retained; no constituent-existence premise is added.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_geometricBorel_spherical_covering_complementarySeries
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [HasCentralRadical ℝ (Tangent G)]
    (B T : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (hBclosed : IsClosedSubgroupScheme G B)
    [Smooth (B : Grp (Over S)).X.hom] [GeometricallyConnected (B : Grp (Over S)).X.hom]
    (hT : IsClosedSubgroupScheme G T) (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (hTB : T ≤ B) :
    let A := (T : Grp (Over S))
    let C := (B : Grp (Over S))
    let Q := subgroupSchemePoints G B pt
    let : IsClosedImmersion T.arrow.hom.hom.left := hT
    let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
        (show (pt ⟶ A.X) →* (pt ⟶ G.X) from
          ((yonedaGrp.map T.arrow).app (op pt)).hom)).toLinearMap.range = a.toSubmodule →
      ∀ (f : a.root → S₂ →* (pt ⟶ G.X))
        (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G),
        (∀ α, ContMDiff I₂ (Chart G) ∞ (f α)) → (∀ α, f α ≠ 1) →
        (∀ α (X : GroupLieAlgebra I₂ S₂),
          LieGroups.homLieDifferential (I := I₂) (J := Chart G) (f α) X =
            φ α (sl2TangentLieEquiv X)) →
        (∀ α, φ α sl2E ∈ rootSpace a (α.1 : a → ℝ)) →
        (∀ α, φ α sl2F ∈ rootSpace a (-(α.1 : a → ℝ))) →
        ∀ (ϑ : G ⟶ G) (_hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (pt ⟶ G.X))
          (_hreal : ∀ x, θ x = x ≫ ϑ.hom.hom),
          @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
            {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z} →
          borelThetaIntersection θ Q = subgroupSchemePoints G T pt →
          ∀ {EB EK : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
            [FiniteDimensional ℝ EB] [NormedAddCommGroup EK] [NormedSpace ℝ EK]
            [FiniteDimensional ℝ EK]
            [ChartedSpace EB Q] [LieGroup 𝓘(ℝ, EB) ∞ Q]
            [ChartedSpace EK (cartanFixedSubgroup θ)]
            [LieGroup 𝓘(ℝ, EK) ∞ (cartanFixedSubgroup θ)],
            ∃ H : a, (∀ α : a.root, α.1 H ≠ 0) ∧
              ∃ (s : A ⟶ C) (p : C ⟶ A),
                s ≫ B.arrow = T.arrow ∧ s ≫ p = 𝟙 A ∧
                let i : (pt ⟶ C.X) →* (pt ⟶ G.X) :=
                  ((yonedaGrp.map B.arrow).app (op pt)).hom
                let j : (pt ⟶ A.X) →* (pt ⟶ G.X) :=
                  ((yonedaGrp.map T.arrow).app (op pt)).hom
                let pR : (pt ⟶ C.X) →* (pt ⟶ A.X) :=
                  ((yonedaGrp.map p).app (op pt)).hom
                let tangentCoordinates :=
                  LieGroups.lieAlgebraModelEquiv (I := Chart A) (G := pt ⟶ A.X)
                ∃ m : Q →* compactCartanIntersection θ Q,
                  ∃ logA : Q →* Multiplicative (Model A),
                    Continuous m ∧ ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, Model A) ∞ (fun b ↦ (logA b).toAdd) ∧
                    (∀ x : pt ⟶ C.X,
                      (m (i.rangeRestrict x) : pt ⟶ G.X) *
                        j (lieGroupExp (I := Chart A)
                          (tangentCoordinates.symm (logA (i.rangeRestrict x)).toAdd)) =
                            j (pR x)) ∧
                    (∀ b : Q, (b : pt ⟶ G.X) ∈
                      Subgroup.connectedComponentOfOne (pt ⟶ G.X) →
                        (m b : pt ⟶ G.X) ∈
                          Subgroup.connectedComponentOfOne (pt ⟶ G.X)) ∧
                    (∀ x : pt ⟶ C.X, i x ∈
                      Subgroup.connectedComponentOfOne (pt ⟶ G.X) ↔
                        j (pR x) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X)) ∧
                    ContMDiff 𝓘(ℝ, EB) (Chart G) ∞ Q.subtype ∧
                    (mfderiv 𝓘(ℝ, EB) (Chart G) Q.subtype 1).toLinearMap.range =
                      a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
                        (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) ∧
                    (∀ x : compactCartanIntersection θ Q, m (Subgroup.inclusion
                      ((compactCartanIntersection_eq θ Q).le.trans inf_le_left) x) = x) ∧
                    ContractibleSpace m.ker ∧ SimplyConnectedSpace m.ker ∧
                    LocallyPathConnectedSpace m.ker ∧
              ∃ b : (pt ⟶ G.X) → Q,
                ∃ k : (pt ⟶ G.X) → cartanFixedSubgroup θ,
                  ContMDiff (Chart G) 𝓘(ℝ, EB) ∞ b ∧
                  ContMDiff (Chart G) 𝓘(ℝ, EK) ∞ k ∧
                  (∀ g, (b g : pt ⟶ G.X) * (k g : pt ⟶ G.X) = g ∧ m (b g) = 1 ∧
                    (b g : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) ∧
                    ((k g : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) ↔
                      g ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X))) ∧
                  (∀ x : cartanFixedSubgroup θ, b x = 1 ∧ k x = x) ∧
                  (∀ (positiveRoots : Finset (Model A →ₗ[ℝ] ℝ))
                    (ν : Model A →ₗ[ℝ] ℂ),
                    let P := normalizedPrincipalSeries (Chart G) Q (cartanFixedSubgroup θ)
                      m logA (Representation.trivial ℂ (compactCartanIntersection θ Q) ℂ)
                      positiveRoots ν
                    let : AddCommGroup P.toSubmodule :=
                      Submodule.addCommGroup (R := ℂ) P.toSubmodule
                    IsSmoothLocallyFinite (I := 𝓘(ℝ, EK)) P.toRepresentation ∧
                      Module.finrank ℂ P.toRepresentation.invariants = 1 ∧
                      HasDistinguishedJointTypeSubquotient
                        (Representation.trivial ℂ (cartanFixedSubgroup θ) ℂ)
                        P.toRepresentation
                        (normalizedPrincipalSeriesLieAction (Chart G) Q
                          (cartanFixedSubgroup θ) m logA
                          (Representation.trivial ℂ (compactCartanIntersection θ Q) ℂ)
                          positiveRoots ν)) ∧
                    ∀ {Ehat Hhat Ghat : Type*}
                      [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [CompleteSpace Ehat]
                      [FiniteDimensional ℝ Ehat] [TopologicalSpace Hhat]
                      (Ihat : ModelWithCorners ℝ Ehat Hhat)
                      [Group Ghat] [TopologicalSpace Ghat] [ChartedSpace Hhat Ghat]
                      [LieGroup Ihat ∞ Ghat] [BoundarylessManifold Ihat Ghat] [T2Space Ghat]
                      (q : Ghat →* (pt ⟶ G.X)) (hq : IsCoveringMap (q : Ghat → (pt ⟶ G.X)))
                      (hqs : Function.Surjective q) (hd : IsLocalDiffeomorph Ihat (Chart G) ∞ q),
                      let M := compactCartanIntersection θ Q
                      let K := cartanFixedSubgroup θ
                      letI monoidK : Monoid K := (Subgroup.toGroup K).toMonoid
                      let hMQ : M ≤ Q :=
                        ((compactCartanIntersection_eq θ Q).le.trans inf_le_left)
                      ∀ positiveRoots : Finset (Model A →ₗ[ℝ] ℝ),
                      let cT := LieGroups.lieAlgebraModelEquiv (I := Chart A) (G := pt ⟶ A.X)
                      let dq := LieGroups.homLieHom (I := Ihat) (J := Chart G) q hd.contMDiff
                      let dj := LieGroups.homLieHom (I := Chart A) (J := Chart G) j
                        (TauCeti.Lie.contMDiff_of_continuous_monoidHom _
                          (continuous_realPoints_postcomp T.arrow.hom.hom))
                      let ahat := dj.range.comap dq
                      ∃ (mhat : Q.comap q →* M.comap q) (eA : ahat ≃ₗ[ℝ] Model A)
                        (loghat : Q.comap q →* Multiplicative ahat),
                        Continuous mhat ∧
                        (∀ x : M.comap q, mhat (Subgroup.inclusion (Subgroup.comap_mono hMQ) x) = x) ∧
                        (∀ b, q.subgroupComap M (mhat b) = m (q.subgroupComap Q b)) ∧
                        (∀ X : ahat, dq (X : GroupLieAlgebra Ihat Ghat) = dj (cT.symm (eA X))) ∧
                        (∀ b, eA (loghat b).toAdd = (logA (q.subgroupComap Q b)).toAdd) ∧
                        let positiveRootsHat := positiveRoots.image (fun α ↦ α.comp eA.toLinearMap)
                        let P := fun ν : Model A →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries (Chart G) Q K m logA
                          (Representation.trivial ℂ M ℂ) positiveRoots ν
                        let : ∀ ν, AddCommGroup (P ν).toSubmodule :=
                          fun ν ↦ Submodule.addCommGroup (R := ℂ) (P ν).toSubmodule
                        let Q := fun η : ahat →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries Ihat
                          (Q.comap q) (K.comap q) mhat loghat
                          (Representation.trivial ℂ (M.comap q) ℂ) positiveRootsHat η
                        let : ∀ η, AddCommGroup (Q η).toSubmodule :=
                          fun η ↦ Submodule.addCommGroup (R := ℂ) (Q η).toSubmodule
                        (∀ η, HasDistinguishedJointTypeSubquotient
                          (Representation.trivial ℂ (K.comap q) ℂ) (Q η).toRepresentation
                          (normalizedPrincipalSeriesLieAction Ihat (Q.comap q) (K.comap q) mhat loghat
                            (Representation.trivial ℂ (M.comap q) ℂ) positiveRootsHat η)) ∧
                        distinguishedComplementarySeries (Representation.trivial ℂ K ℂ)
                            (fun ν ↦ (P ν).toRepresentation)
                            (fun ν ↦ normalizedPrincipalSeriesLieAction (Chart G) Q K m logA
                              (Representation.trivial ℂ M ℂ) positiveRoots ν) =
                          (fun ν : Model A →ₗ[ℝ] ℂ ↦ ν.comp eA.toLinearMap) ⁻¹'
                            distinguishedComplementarySeries (Representation.trivial ℂ (K.comap q) ℂ)
                              (fun η ↦ (Q η).toRepresentation)
                              (fun η ↦ normalizedPrincipalSeriesLieAction Ihat (Q.comap q) (K.comap q)
                                mhat loghat (Representation.trivial ℂ (M.comap q) ℂ) positiveRootsHat η) := by
  dsimp only
  let A := (T : Grp (Over S))
  let C := (B : Grp (Over S))
  let Q := subgroupSchemePoints G B pt
  let : IsClosedImmersion T.arrow.hom.hom.left := hT
  let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  let : Smooth (G.X.left ↘ S) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ S) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  intro a _ _ ha f φ hf hfn hφ hE hF ϑ hϑ θ hreal hc hA EB EK _ _ _ _ _ _ _ _ _ _
  let : CompleteSpace EB := FiniteDimensional.complete ℝ EB
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let K := cartanFixedSubgroup θ
  let M := compactCartanIntersection θ Q
  let : CompactSpace K :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hreal hc
  obtain ⟨H, hreg, s, p, hs, hsp, m, logA, hmc, hlogs, hfactor, hmcomp,
      hcomp, hBi, hrange, hret, hcontract, hsim, hlocal, b, k, hbs, hks,
      hbk, honK, hfamily⟩ :=
    exists_geometricBorel_spherical_principalSeries B T hB hBclosed
      hT hSplit hTB a ha f φ hf hfn hφ hE hF ϑ hϑ θ hreal hc hA
  refine ⟨H, hreg, s, p, hs, hsp, m, logA, hmc, hlogs, hfactor, hmcomp,
    hcomp, hBi, hrange, hret, hcontract, hsim, hlocal, b, k, hbs, hks,
    hbk, honK, hfamily, ?_⟩
  intro Ehat Hhat Ghat _ _ _ _ _ Ihat _ _ _ _ _ _ q hq hqs hd
  run_tac Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let target ← Lean.Meta.whnf (← goal.getType)
    let next ← goal.replaceTargetDefEq target
    Lean.Elab.Tactic.replaceMainGoal [next]
  intro positiveRoots
  let : SimplyConnectedSpace m.ker := hsim
  let : LocallyPathConnectedSpace m.ker := hlocal
  let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
  have hj : IsClosedEmbedding j :=
    isClosedEmbedding_realPoints_closedImmersion T.arrow.hom.hom
  have hjs : ContMDiff (Chart A) (Chart G) ∞ j :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _
      (continuous_realPoints_postcomp T.arrow.hom.hom)
  have hMQ : M ≤ Q := (compactCartanIntersection_eq θ Q).le.trans inf_le_left
  have hcomparison := exists_sphericalComplementarySeries_covering_preimage_eq
    A hSplit Ihat (Chart G) q hq hqs hd j hj.injective hjs Q K M hMQ
    m hmc hret logA positiveRoots (fun ν ↦ (hfamily positiveRoots ν).2.2)
  run_tac Lean.Elab.Tactic.withMainContext do
    let hcomparison ← Lean.Meta.getLocalDeclFromUserName `hcomparison
    Lean.Elab.Tactic.closeMainGoal `exact hcomparison.toExpr

end Langlands.RealCoveringGroups

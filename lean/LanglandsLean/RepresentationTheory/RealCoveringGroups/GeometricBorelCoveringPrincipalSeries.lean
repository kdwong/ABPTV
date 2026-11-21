import Lean
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelKernelTopology
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCartanPrincipalSeries

/-!
# Original geometric Borel principal series under a smooth covering

The same original algebraic maps and inducing factors give the logarithm
in the actual covering Cartan. The original kernel topology discharges
the retraction-lifting hypotheses. Literal normalized principal-series
pullback then holds uniformly for the original scalar inducing characters,
positive root sets and parameters.

`Multiplicative` writes additive logarithms as group homomorphisms.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite Topology TauCeti
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped Classical CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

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

local instance geometricBorelCoveringPrincipalPointTopologicalGroup (A : Grp (Over S))
    [IsAffine A.X.left] [Smooth A.X.hom] :
    IsTopologicalGroup (pt ⟶ A.X) := topologicalGroup_of_lieGroup (Chart A) ∞

local instance geometricBorelCoveringPrincipalAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 3000000 in
/-- The original geometric Borel yields the actual covering-Cartan maps,
their logarithm and positive-factor identities, and literal normalized
principal-series pullback for all scalar inducing characters and parameters.
All original geometric, component and positive-root differential conclusions
are retained; kernel topology and logarithm commutation are not assumed.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_geometricBorel_covering_principalSeries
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
    let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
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
          (_hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
          [CompactSpace (cartanFixedSubgroup θ)],
          borelThetaIntersection θ Q = subgroupSchemePoints G T pt →
          ∀ {E HB : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
            [FiniteDimensional ℝ E] [TopologicalSpace HB] (IB : ModelWithCorners ℝ E HB)
            [ChartedSpace HB Q] [LieGroup IB ∞ Q],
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
                    Continuous m ∧ ContMDiff IB 𝓘(ℝ, Model A) ∞ (fun b ↦ (logA b).toAdd) ∧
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
                    ContMDiff IB (Chart G) ∞ Q.subtype ∧
                    (mfderiv IB (Chart G) Q.subtype 1).toLinearMap.range =
                      a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
                        (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) ∧
                    (∀ x : compactCartanIntersection θ Q, m (Subgroup.inclusion
                      ((compactCartanIntersection_eq θ Q).le.trans inf_le_left) x) = x) ∧
                    ContractibleSpace m.ker ∧ SimplyConnectedSpace m.ker ∧
                    LocallyPathConnectedSpace m.ker ∧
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
                      let c := LieGroups.lieAlgebraModelEquiv
                        (I := Chart A) (G := pt ⟶ A.X)
                      let d := LieGroups.homLieHom (I := Ihat) (J := Chart G) q hd.contMDiff
                      let u := LieGroups.homLieHom (I := Chart A) (J := Chart G) j
                        (TauCeti.Lie.contMDiff_of_continuous_monoidHom _
                          (continuous_realPoints_postcomp T.arrow.hom.hom))
                      let ahat := u.range.comap d
                      ∃ (mhat : Q.comap q →* M.comap q) (eA : ahat ≃ₗ[ℝ] Model A)
                        (loghat : Q.comap q →* Multiplicative ahat)
                        (positive : Multiplicative (Model A) →* Ghat),
                        Continuous mhat ∧
                        (∀ x : M.comap q,
                          mhat (Subgroup.inclusion (Subgroup.comap_mono hMQ) x) = x) ∧
                        (∀ b, q.subgroupComap M (mhat b) = m (q.subgroupComap Q b)) ∧
                        (∀ X : ahat, d (X : GroupLieAlgebra Ihat Ghat) = u (c.symm (eA X))) ∧
                        ContMDiff 𝓘(ℝ, Model A) Ihat ∞ (fun X ↦ positive (Multiplicative.ofAdd X)) ∧
                        Function.Injective positive ∧
                        (∀ X, q (positive (Multiplicative.ofAdd X)) =
                          j (lieGroupExp (I := Chart A) (c.symm X))) ∧
                        (∀ b, eA (loghat b).toAdd = (logA (q.subgroupComap Q b)).toAdd) ∧
                        (∀ b, lieGroupExp (I := Ihat)
                            ((loghat b).toAdd : GroupLieAlgebra Ihat Ghat) =
                          positive (logA (q.subgroupComap Q b))) ∧
                        ∀ (δ : Representation ℂ M ℂ)
                          (positiveRoots : Finset (Model A →ₗ[ℝ] ℝ))
                          (ν : Model A →ₗ[ℝ] ℂ),
                          let positiveRootsHat :=
                            positiveRoots.image (fun α ↦ α.comp eA.toLinearMap)
                          let νhat := ν.comp eA.toLinearMap
                          let P := normalizedPrincipalSeries (Chart G) Q K m logA
                            δ positiveRoots ν
                          let : AddCommGroup P.toSubmodule :=
                            Submodule.addCommGroup (R := ℂ) P.toSubmodule
                          let Phat := normalizedPrincipalSeries Ihat (Q.comap q) (K.comap q)
                            mhat loghat (δ.comp (q.subgroupComap M)) positiveRootsHat νhat
                          let : AddCommGroup Phat.toSubmodule :=
                            Submodule.addCommGroup (R := ℂ) Phat.toSubmodule
                          let dq := LieGroups.homLieDifferential (I := Ihat) (J := Chart G) q
                          let ρP : Representation ℂ K P.toSubmodule := P.toRepresentation
                          let ρhat : Representation ℂ (K.comap q) Phat.toSubmodule :=
                            Phat.toRepresentation
                          let dP := normalizedPrincipalSeriesLieAction (Chart G) Q K m logA
                            δ positiveRoots ν
                          let dhat := normalizedPrincipalSeriesLieAction Ihat (Q.comap q)
                            (K.comap q) mhat loghat (δ.comp (q.subgroupComap M))
                            positiveRootsHat νhat
                          ∃ e : Representation.Equiv (ρP.comp (q.subgroupComap K)) ρhat,
                            (∀ f x, (e f).val.val x = f.val.val (q x)) ∧
                            ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra Ihat Ghat) (f : P.toSubmodule),
                              e (dP (TensorProduct.map LinearMap.id dq.toLinearMap X) f) =
                                dhat X (e f) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let target ← Lean.Meta.whnf (← goal.getType)
    let next ← goal.replaceTargetDefEq target
    Lean.Elab.Tactic.replaceMainGoal [next]
  let A := (T : Grp (Over S))
  let C := (B : Grp (Over S))
  let Q := subgroupSchemePoints G B pt
  let : IsClosedImmersion T.arrow.hom.hom.left := hT
  let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  intro a _ _ ha f φ hf hfn hφ hE hF ϑ hϑ θ hreal _ hA E HB _ _ _ _ IB _ _
  obtain ⟨H, hreg, s, p, hs, hsp, m, logA, hmc, hlogs, hfactor, hmcomp, hcomp,
      hinc, hrange, hret, hcontract, hsim, hlocal, _⟩ :=
    exists_geometricBorel_covering_inducing_factors B T hB hBclosed hT hSplit hTB
      a ha f φ hf hfn hφ hE hF ϑ hϑ θ hreal hA IB
  refine ⟨H, hreg, s, p, hs, hsp, m, logA, hmc, hlogs, hfactor, hmcomp, hcomp,
    hinc, hrange, hret, hcontract, hsim, hlocal, ?_⟩
  intro Ehat Hhat Ghat _ _ _ _ _ Ihat _ _ _ _ _ _ q hq hqs hd
  let : SimplyConnectedSpace m.ker := hsim
  let : LocallyPathConnectedSpace m.ker := hlocal
  let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
  have hji : Function.Injective j :=
    (isClosedEmbedding_realPoints_closedImmersion T.arrow.hom.hom).injective
  have hjs : ContMDiff (Chart A) (Chart G) ∞ j :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _
      (continuous_realPoints_postcomp T.arrow.hom.hom)
  have hcomparison := exists_normalizedPrincipalSeries_covering_of_splitCartan
    A hSplit Ihat (Chart G) q hq hqs hd j hji hjs
    Q (cartanFixedSubgroup θ) (compactCartanIntersection θ Q)
    ((compactCartanIntersection_eq θ Q).le.trans inf_le_left) m hmc hret logA
  run_tac Lean.Elab.Tactic.withMainContext do
    let hcomparison ← Lean.Meta.getLocalDeclFromUserName `hcomparison
    Lean.Elab.Tactic.closeMainGoal `exact hcomparison.toExpr

end Langlands.RealCoveringGroups

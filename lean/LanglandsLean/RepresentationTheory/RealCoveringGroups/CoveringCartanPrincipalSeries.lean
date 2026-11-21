import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCartanLogarithm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringInducingProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeriesPullback

/-!
# Normalized principal series in the actual covering Cartan

The lifted retraction and actual covering-Cartan logarithm are constructed
before applying literal normalized principal-series pullback. Their
commuting identities are conclusions, uniformly in the original finite
Cartan representation, positive roots and parameter.

`Multiplicative` writes additive logarithms as group homomorphisms.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped Classical CategoryTheory.MonObj ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "V" T:arg => (Fin (realPointsDimension (Over.left (Grp.X T))) → ℝ)
local notation "Chart" T:arg => 𝓘(ℝ, V T)

local instance coveringPrincipalOver (T : Grp (Over S)) : T.X.left.Over S := ⟨T.X.hom⟩
local instance coveringPrincipalGrpObj (T : Grp (Over S)) :
    GrpObj (T.X.left.asOver S) := T.grp
local instance coveringPrincipalTopology (T : Grp (Over S)) :
    TopologicalSpace (pt ⟶ T.X) := realPointsTopology T.X.left
local instance coveringPrincipalTopologicalGroup (T : Grp (Over S)) [IsAffine T.X.left] :
    IsTopologicalGroup (pt ⟶ T.X) := realPoints_isTopologicalGroup (G := T.X.left)
local instance coveringPrincipalCharts (T : Grp (Over S)) [IsAffine T.X.left]
    [Smooth (T.X.left ↘ S)] : ChartedSpace (V T) (pt ⟶ T.X) :=
  realPointsChartedSpace T.X.left
local instance coveringPrincipalLieGroup (T : Grp (Over S)) [IsAffine T.X.left]
    [Smooth (T.X.left ↘ S)] : LieGroup (Chart T) ∞ (pt ⟶ T.X) :=
  realPoints_lieGroup T.X.left
local instance coveringPrincipalT2 (T : Grp (Over S)) [IsAffine T.X.left] :
    T2Space (pt ⟶ T.X) := realPoints_t2Space T.X.left
local instance coveringPrincipalRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable (T : Grp (Over S)) (hT : IsSplitTorus ℝ T)
  [IsAffine T.X.left] [Smooth (T.X.left ↘ S)]
  {Ehat Hhat E H Ghat G : Type*}
  [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [CompleteSpace Ehat]
  [FiniteDimensional ℝ Ehat] [TopologicalSpace Hhat]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (Ihat : ModelWithCorners ℝ Ehat Hhat) (I : ModelWithCorners ℝ E H)
  [Group Ghat] [TopologicalSpace Ghat] [ChartedSpace Hhat Ghat] [LieGroup Ihat ∞ Ghat]
  [BoundarylessManifold Ihat Ghat] [T2Space Ghat]
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]

include hT


variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 1800000 in
/-- Construct the actual inverse-image Cartan maps and compare the original
normalized principal series by literal function pullback. The logarithm
takes values in the actual Cartan inverse image under the covering
differential and exponentiates to the lifted original positive factor.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_normalizedPrincipalSeries_covering_of_splitCartan
    (q : Ghat →* G) (hq : IsCoveringMap (q : Ghat → G))
    (hqs : Function.Surjective q) (hd : IsLocalDiffeomorph Ihat I ∞ q)
    (j : (pt ⟶ T.X) →* G) (hj : Function.Injective j)
    (hjs : ContMDiff (Chart T) I ∞ j)
    (B K M : Subgroup G) (hMB : M ≤ B)
    (m : B →* M) (hm : Continuous m)
    (hret : ∀ x : M, m (Subgroup.inclusion hMB x) = x)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (logA : B →* Multiplicative (V T)) :
    let c := LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
    let d := LieGroups.homLieHom (I := Ihat) (J := I) q hd.contMDiff
    let u := LieGroups.homLieHom (I := Chart T) (J := I) j hjs
    let ahat := u.range.comap d
    ∃ (mhat : B.comap q →* M.comap q) (eA : ahat ≃ₗ[ℝ] V T)
      (loghat : B.comap q →* Multiplicative ahat) (a : Multiplicative (V T) →* Ghat),
      Continuous mhat ∧
      (∀ x : M.comap q, mhat (Subgroup.inclusion (Subgroup.comap_mono hMB) x) = x) ∧
      (∀ b, q.subgroupComap M (mhat b) = m (q.subgroupComap B b)) ∧
      (∀ X : ahat, d (X : GroupLieAlgebra Ihat Ghat) = u (c.symm (eA X))) ∧
      ContMDiff 𝓘(ℝ, V T) Ihat ∞ (fun X ↦ a (Multiplicative.ofAdd X)) ∧
      Function.Injective a ∧
      (∀ X, q (a (Multiplicative.ofAdd X)) = j (lieGroupExp (I := Chart T) (c.symm X))) ∧
      (∀ b, eA (loghat b).toAdd = (logA (q.subgroupComap B b)).toAdd) ∧
      (∀ b, lieGroupExp (I := Ihat) ((loghat b).toAdd : GroupLieAlgebra Ihat Ghat) =
        a (logA (q.subgroupComap B b))) ∧
      ∀ (δ : Representation ℂ M W) (positiveRoots : Finset (V T →ₗ[ℝ] ℝ))
        (ν : V T →ₗ[ℝ] ℂ),
        let positiveRootsHat := positiveRoots.image (fun α ↦ α.comp eA.toLinearMap)
        let νhat := ν.comp eA.toLinearMap
        let P := normalizedPrincipalSeries I B K m logA δ positiveRoots ν
        let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
        let Q := normalizedPrincipalSeries Ihat (B.comap q) (K.comap q) mhat loghat
          (δ.comp (q.subgroupComap M)) positiveRootsHat νhat
        let : AddCommGroup Q.toSubmodule := Submodule.addCommGroup (R := ℂ) Q.toSubmodule
        let dq := LieGroups.homLieDifferential (I := Ihat) (J := I) q
        ∃ e : Representation.Equiv
            (P.toRepresentation.comp (q.subgroupComap K)) Q.toRepresentation,
          (∀ f x, (e f).val.val x = f.val.val (q x)) ∧
          ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra Ihat Ghat) (f : P.toSubmodule),
            e (normalizedPrincipalSeriesLieAction I B K m logA δ positiveRoots ν
              (TensorProduct.map LinearMap.id dq.toLinearMap X) f) =
            normalizedPrincipalSeriesLieAction Ihat (B.comap q) (K.comap q) mhat loghat
              (δ.comp (q.subgroupComap M)) positiveRootsHat νhat X (e f) := by
  let coveringPrincipalBaseTopological : IsTopologicalGroup G :=
    topologicalGroup_of_lieGroup I ∞
  let coveringPrincipalTargetTopological : IsTopologicalGroup Ghat :=
    topologicalGroup_of_lieGroup Ihat ∞
  obtain ⟨mhat, hmc, hcomm, hfix⟩ :=
    exists_preimage_inducing_cartan_projection q hq B M hMB m hm hret
  obtain ⟨eA, loghat, a, heA, ha, hinj, hqa, hlog, hexp⟩ :=
    exists_covering_splitCartan_logarithm T hT Ihat I q hq hd j hj hjs B logA
  refine ⟨mhat, eA, loghat, a, hmc, hfix, hcomm, heA, ha, hinj, hqa, hlog, hexp, ?_⟩
  intro δ positiveRoots ν
  exact exists_equiv_normalizedPrincipalSeries_pullback_of_cartan_maps
    Ihat I q hqs hd B K (q.subgroupComap M) mhat m loghat logA eA hcomm hlog
    δ positiveRoots ν

end Langlands.RealCoveringGroups

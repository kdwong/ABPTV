import Lean
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSphericalPrincipalSeries

/-!
# Literal spherical complementary-series sets under a covering

The source and target families retain their own original compact and real
Lie algebra actions. The target family is parametrized by its own actual
Cartan dual. The equality uses preimage under the dual of the actual Cartan
equivalence, chosen once for every parameter. Both constituents exist.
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

local instance coveringComplementaryOver (T : Grp (Over S)) : T.X.left.Over S := ⟨T.X.hom⟩
local instance coveringComplementaryGrpObj (T : Grp (Over S)) :
    GrpObj (T.X.left.asOver S) := T.grp
local instance coveringComplementaryTopology (T : Grp (Over S)) :
    TopologicalSpace (pt ⟶ T.X) := realPointsTopology T.X.left
local instance coveringComplementaryTopologicalGroup (T : Grp (Over S)) [IsAffine T.X.left] :
    IsTopologicalGroup (pt ⟶ T.X) := realPoints_isTopologicalGroup (G := T.X.left)
local instance coveringComplementaryCharts (T : Grp (Over S)) [IsAffine T.X.left]
    [Smooth (T.X.left ↘ S)] : ChartedSpace (V T) (pt ⟶ T.X) :=
  realPointsChartedSpace T.X.left
local instance coveringComplementaryLieGroup (T : Grp (Over S)) [IsAffine T.X.left]
    [Smooth (T.X.left ↘ S)] : LieGroup (Chart T) ∞ (pt ⟶ T.X) :=
  realPoints_lieGroup T.X.left
local instance coveringComplementaryT2 (T : Grp (Over S)) [IsAffine T.X.left] :
    T2Space (pt ⟶ T.X) := realPoints_t2Space T.X.left
local instance coveringComplementaryRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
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




set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 3000000 in
/-- The two literal original spherical complementary-series sets agree
under the dual of the constructed actual covering Cartan equivalence.
The target has its own Cartan parameter space and original real actions;
its distinguished constituent exists for every target parameter.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_sphericalComplementarySeries_covering_preimage_eq
    (q : Ghat →* G) (hq : IsCoveringMap (q : Ghat → G))
    (hqs : Function.Surjective q) (hd : IsLocalDiffeomorph Ihat I ∞ q)
    (j : (pt ⟶ T.X) →* G) (hj : Function.Injective j)
    (hjs : ContMDiff (Chart T) I ∞ j)
    (B K M : Subgroup G) (hMB : M ≤ B)
    (m : B →* M) (hm : Continuous m)
    (hret : ∀ x : M, m (Subgroup.inclusion hMB x) = x)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (logA : B →* Multiplicative (V T))
    (positiveRoots : Finset (V T →ₗ[ℝ] ℝ))
    (hD : ∀ ν : V T →ₗ[ℝ] ℂ,
      let P := normalizedPrincipalSeries I B K m logA
        (Representation.trivial ℂ M ℂ) positiveRoots ν
      let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
      HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K ℂ)
        P.toRepresentation (normalizedPrincipalSeriesLieAction I B K m logA
          (Representation.trivial ℂ M ℂ) positiveRoots ν)) :
    let cT := LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
    let dq := LieGroups.homLieHom (I := Ihat) (J := I) q hd.contMDiff
    let dj := LieGroups.homLieHom (I := Chart T) (J := I) j hjs
    let ahat := dj.range.comap dq
    ∃ (mhat : B.comap q →* M.comap q) (eA : ahat ≃ₗ[ℝ] V T)
      (loghat : B.comap q →* Multiplicative ahat),
      Continuous mhat ∧
      (∀ x : M.comap q, mhat (Subgroup.inclusion (Subgroup.comap_mono hMB) x) = x) ∧
      (∀ b, q.subgroupComap M (mhat b) = m (q.subgroupComap B b)) ∧
      (∀ X : ahat, dq (X : GroupLieAlgebra Ihat Ghat) = dj (cT.symm (eA X))) ∧
      (∀ b, eA (loghat b).toAdd = (logA (q.subgroupComap B b)).toAdd) ∧
      let positiveRootsHat := positiveRoots.image (fun α ↦ α.comp eA.toLinearMap)
      let P := fun ν : V T →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries I B K m logA
        (Representation.trivial ℂ M ℂ) positiveRoots ν
      let : ∀ ν, AddCommGroup (P ν).toSubmodule :=
        fun ν ↦ Submodule.addCommGroup (R := ℂ) (P ν).toSubmodule
      let Q := fun η : ahat →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries Ihat
        (B.comap q) (K.comap q) mhat loghat
        (Representation.trivial ℂ (M.comap q) ℂ) positiveRootsHat η
      let : ∀ η, AddCommGroup (Q η).toSubmodule :=
        fun η ↦ Submodule.addCommGroup (R := ℂ) (Q η).toSubmodule
      (∀ η, HasDistinguishedJointTypeSubquotient
        (Representation.trivial ℂ (K.comap q) ℂ) (Q η).toRepresentation
        (normalizedPrincipalSeriesLieAction Ihat (B.comap q) (K.comap q) mhat loghat
          (Representation.trivial ℂ (M.comap q) ℂ) positiveRootsHat η)) ∧
      distinguishedComplementarySeries (Representation.trivial ℂ K ℂ)
          (fun ν ↦ (P ν).toRepresentation)
          (fun ν ↦ normalizedPrincipalSeriesLieAction I B K m logA
            (Representation.trivial ℂ M ℂ) positiveRoots ν) =
        (fun ν : V T →ₗ[ℝ] ℂ ↦ ν.comp eA.toLinearMap) ⁻¹'
          distinguishedComplementarySeries (Representation.trivial ℂ (K.comap q) ℂ)
            (fun η ↦ (Q η).toRepresentation)
            (fun η ↦ normalizedPrincipalSeriesLieAction Ihat (B.comap q) (K.comap q)
              mhat loghat (Representation.trivial ℂ (M.comap q) ℂ) positiveRootsHat η) := by
  obtain ⟨mhat, eA, loghat, positive, r, cG, hmc, hfix, hcomm, heA, ha, hinj,
      hqa, hlog, hexp, hr, hcG, hctmul, hcover⟩ :=
    exists_sphericalPrincipalSeries_covering_comparison T hT Ihat I q hq hqs hd
      j hj hjs B K M hMB m hm hret logA
  refine ⟨mhat, eA, loghat, hmc, hfix, hcomm, heA, hlog, ?_, ?_⟩
  · intro η
    let ν := η.comp eA.symm.toLinearMap
    obtain ⟨_, _, _, hDhat, _⟩ := hcover positiveRoots ν (hD ν)
    have hν : ν.comp eA.toLinearMap = η := by
      apply LinearMap.ext
      intro X
      exact congrArg η (eA.symm_apply_apply X)
    simpa only [hν] using hDhat
  · ext ν
    obtain ⟨_, _, _, _, hU⟩ := hcover positiveRoots ν (hD ν)
    exact hU.symm

end Langlands.RealCoveringGroups

import Lean
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCartanPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalSurjectiveRealUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieEquivalence

/-!
# Original spherical principal series under the constructed covering Cartan maps

The original finite Cartan retraction, logarithm and positive exponential
factor are constructed once for all parameters. Literal principal-series
pullback and the actual real and complex covering differentials compare
the two original distinguished spherical constituents and real forms.

`Multiplicative` writes additive Cartan logarithms as group homomorphisms.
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

local instance sphericalCoveringOver (T : Grp (Over S)) : T.X.left.Over S := ⟨T.X.hom⟩
local instance sphericalCoveringGrpObj (T : Grp (Over S)) :
    GrpObj (T.X.left.asOver S) := T.grp
local instance sphericalCoveringTopology (T : Grp (Over S)) :
    TopologicalSpace (pt ⟶ T.X) := realPointsTopology T.X.left
local instance sphericalCoveringTopologicalGroup (T : Grp (Over S)) [IsAffine T.X.left] :
    IsTopologicalGroup (pt ⟶ T.X) := realPoints_isTopologicalGroup (G := T.X.left)
local instance sphericalCoveringCharts (T : Grp (Over S)) [IsAffine T.X.left]
    [Smooth (T.X.left ↘ S)] : ChartedSpace (V T) (pt ⟶ T.X) :=
  realPointsChartedSpace T.X.left
local instance sphericalCoveringLieGroup (T : Grp (Over S)) [IsAffine T.X.left]
    [Smooth (T.X.left ↘ S)] : LieGroup (Chart T) ∞ (pt ⟶ T.X) :=
  realPoints_lieGroup T.X.left
local instance sphericalCoveringT2 (T : Grp (Over S)) [IsAffine T.X.left] :
    T2Space (pt ⟶ T.X) := realPoints_t2Space T.X.left
local instance sphericalCoveringRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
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
/-- Construct the original covering Cartan maps and compare the original
spherical families, their distinguished constituents and their real
unitarity predicates. The maps and covering differentials are chosen once
for the entire family. Each quotient uses its own original action algebra.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_sphericalPrincipalSeries_covering_comparison
    (q : Ghat →* G) (hq : IsCoveringMap (q : Ghat → G))
    (hqs : Function.Surjective q) (hd : IsLocalDiffeomorph Ihat I ∞ q)
    (j : (pt ⟶ T.X) →* G) (hj : Function.Injective j)
    (hjs : ContMDiff (Chart T) I ∞ j)
    (B K M : Subgroup G) (hMB : M ≤ B)
    (m : B →* M) (hm : Continuous m)
    (hret : ∀ x : M, m (Subgroup.inclusion hMB x) = x)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (logA : B →* Multiplicative (V T)) :
    let cT := LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
    let dq := LieGroups.homLieHom (I := Ihat) (J := I) q hd.contMDiff
    let dj := LieGroups.homLieHom (I := Chart T) (J := I) j hjs
    let ahat := dj.range.comap dq
    ∃ (mhat : B.comap q →* M.comap q) (eA : ahat ≃ₗ[ℝ] V T)
      (loghat : B.comap q →* Multiplicative ahat) (positive : Multiplicative (V T) →* Ghat)
      (r : GroupLieAlgebra Ihat Ghat ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
      (cG : (ℂ ⊗[ℝ] GroupLieAlgebra Ihat Ghat) ≃ₗ⁅ℂ⁆
        (ℂ ⊗[ℝ] GroupLieAlgebra I G)),
      Continuous mhat ∧
      (∀ x : M.comap q, mhat (Subgroup.inclusion (Subgroup.comap_mono hMB) x) = x) ∧
      (∀ b, q.subgroupComap M (mhat b) = m (q.subgroupComap B b)) ∧
      (∀ X : ahat, dq (X : GroupLieAlgebra Ihat Ghat) = dj (cT.symm (eA X))) ∧
      ContMDiff 𝓘(ℝ, V T) Ihat ∞ (fun X ↦ positive (Multiplicative.ofAdd X)) ∧
      Function.Injective positive ∧
      (∀ X, q (positive (Multiplicative.ofAdd X)) =
        j (lieGroupExp (I := Chart T) (cT.symm X))) ∧
      (∀ b, eA (loghat b).toAdd = (logA (q.subgroupComap B b)).toAdd) ∧
      (∀ b, lieGroupExp (I := Ihat) ((loghat b).toAdd : GroupLieAlgebra Ihat Ghat) =
        positive (logA (q.subgroupComap B b))) ∧
      (∀ X, r X = LieGroups.homLieDifferential (I := Ihat) (J := I) q X) ∧
      (∀ X, cG X = TensorProduct.map LinearMap.id
        (LieGroups.homLieDifferential (I := Ihat) (J := I) q).toLinearMap X) ∧
      (∀ z X, cG (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] r X) ∧
      ∀ (positiveRoots : Finset (V T →ₗ[ℝ] ℝ)) (ν : V T →ₗ[ℝ] ℂ),
        let positiveRootsHat := positiveRoots.image (fun α ↦ α.comp eA.toLinearMap)
        let νhat := ν.comp eA.toLinearMap
        let P := normalizedPrincipalSeries I B K m logA
          (Representation.trivial ℂ M ℂ) positiveRoots ν
        let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
        let Q := normalizedPrincipalSeries Ihat (B.comap q) (K.comap q) mhat loghat
          (Representation.trivial ℂ (M.comap q) ℂ) positiveRootsHat νhat
        let : AddCommGroup Q.toSubmodule := Submodule.addCommGroup (R := ℂ) Q.toSubmodule
        let dP := normalizedPrincipalSeriesLieAction I B K m logA
          (Representation.trivial ℂ M ℂ) positiveRoots ν
        let dQ := normalizedPrincipalSeriesLieAction Ihat (B.comap q) (K.comap q) mhat loghat
          (Representation.trivial ℂ (M.comap q) ℂ) positiveRootsHat νhat
        HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K ℂ)
          P.toRepresentation dP →
        ∃ e : Representation.Equiv (P.toRepresentation.comp (q.subgroupComap K)) Q.toRepresentation,
          (∀ f x, (e f).val.val x = f.val.val (q x)) ∧
          (∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra Ihat Ghat) (f : P.toSubmodule),
            e (dP (cG X) f) = dQ X (e f)) ∧
          HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ (K.comap q) ℂ)
            Q.toRepresentation dQ ∧
          (IsUnitarizableDistinguishedConstituent Q.toRepresentation dQ
              (Representation.trivial ℂ (K.comap q) ℂ) ↔
            IsUnitarizableDistinguishedConstituent P.toRepresentation dP
              (Representation.trivial ℂ K ℂ)) := by
  obtain ⟨mhat, eA, loghat, positive, hmc, hfix, hcomm, heA, ha, hinj, hqa,
      hlog, hexp, hI⟩ :=
    exists_normalizedPrincipalSeries_covering_of_splitCartan (W := ℂ)
      T hT Ihat I q hq hqs hd j hj hjs B K M hMB m hm hret logA
  obtain ⟨r, cG, hr, hcG, hctmul⟩ :=
    exists_real_complex_lieEquiv_of_localDiffeomorph Ihat I q hd
  refine ⟨mhat, eA, loghat, positive, r, cG, hmc, hfix, hcomm, heA, ha, hinj,
    hqa, hlog, hexp, hr, hcG, hctmul, ?_⟩
  intro positiveRoots ν
  run_tac Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let target ← Lean.Meta.whnf (← goal.getType)
    let next ← goal.replaceTargetDefEq target
    Lean.Elab.Tactic.replaceMainGoal [next]
  let positiveRootsHat := positiveRoots.image (fun α ↦ α.comp eA.toLinearMap)
  let νhat := ν.comp eA.toLinearMap
  let P := normalizedPrincipalSeries I B K m logA
    (Representation.trivial ℂ M ℂ) positiveRoots ν
  let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
  let Q := normalizedPrincipalSeries Ihat (B.comap q) (K.comap q) mhat loghat
    (Representation.trivial ℂ (M.comap q) ℂ) positiveRootsHat νhat
  let : AddCommGroup Q.toSubmodule := Submodule.addCommGroup (R := ℂ) Q.toSubmodule
  let dP := normalizedPrincipalSeriesLieAction I B K m logA
    (Representation.trivial ℂ M ℂ) positiveRoots ν
  let dQ := normalizedPrincipalSeriesLieAction Ihat (B.comap q) (K.comap q) mhat loghat
    (Representation.trivial ℂ (M.comap q) ℂ) positiveRootsHat νhat
  intro hDbase
  obtain ⟨e, he, hLie⟩ := hI (Representation.trivial ℂ M ℂ) positiveRoots ν
  have hqK : Function.Surjective (q.subgroupComap K) := by
    intro k
    obtain ⟨x, hx⟩ := hqs (k : G)
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    change q x ∈ K
    rw [hx]
    exact k.property
  have hLieForward (X : ℂ ⊗[ℝ] GroupLieAlgebra Ihat Ghat) (f : P.toSubmodule) :
      e (dP (cG X) f) = dQ X (e f) := by
    rw [hcG]
    exact hLie X f
  have hLieInverse (X : ℂ ⊗[ℝ] GroupLieAlgebra Ihat Ghat) (f : Q.toSubmodule) :
      e.symm (dQ X f) = dP (cG X) (e.symm f) := by
    apply e.injective
    simpa only [e.apply_symm_apply] using (hLieForward X (e.symm f)).symm
  have hDhat :=
    (hasDistinguishedJointTypeSubquotient_trivial_iff_of_surjective_intertwining_equiv
      Q.toRepresentation dQ P.toRepresentation dP (q.subgroupComap K) hqK
      cG.toLieHom cG.surjective e.symm hLieInverse).mpr hDbase
  have hU := isUnitarizableDistinguishedConstituent_iff_of_surjective_real_intertwining_equiv
    Q.toRepresentation dQ P.toRepresentation dP (q.subgroupComap K) hqK
    r cG hctmul e.symm hLieInverse hDbase
  exact ⟨e, he, hLieForward, hDhat, hU⟩

end Langlands.RealCoveringGroups

import Lean
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PositiveCartanCoveringPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalSurjectiveRealUnitarity

/-!
# Original spherical series in positive Cartan coordinates

The original Cartan subalgebra, its original coordinates and its actual
positive exponential are retained. The full disconnected torus need not
lie in the base group. The target uses its own original Cartan dual and
original compact and real Lie algebra actions.

`Multiplicative` writes additive Cartan coordinates as group homomorphisms.
This file belongs to `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped Classical ContDiff Manifold LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance positiveSphericalFamilyRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {Ehat Hhat E H Ghat G V : Type*}
  [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [CompleteSpace Ehat]
  [FiniteDimensional ℝ Ehat] [TopologicalSpace Hhat]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (Ihat : ModelWithCorners ℝ Ehat Hhat) (I : ModelWithCorners ℝ E H)
  [Group Ghat] [TopologicalSpace Ghat] [ChartedSpace Hhat Ghat] [LieGroup Ihat ∞ Ghat]
  [BoundarylessManifold Ihat Ghat] [T2Space Ghat]
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 3000000 in
/-- Construct the original covering Cartan maps and compare the original
spherical families, their distinguished constituents and their real
unitarity predicates. The maps and covering differentials are chosen once
for the entire family. Each quotient uses its own original action algebra.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_sphericalPrincipalSeries_covering_comparison_of_positiveCartan
    (q : Ghat →* G) (hq : IsCoveringMap (q : Ghat → G))
    (hqs : Function.Surjective q) (hd : IsLocalDiffeomorph Ihat I ∞ q)
    (cartan : LieSubalgebra ℝ (GroupLieAlgebra I G)) (c0 : cartan ≃ₗ[ℝ] V)
    (positive0 : Multiplicative V →* G) (hpositive0 : Function.Injective positive0)
    (hpositiveExp : ∀ X : V, positive0 (Multiplicative.ofAdd X) =
      lieGroupExp (I := I) (c0.symm X : GroupLieAlgebra I G))
    (B K M : Subgroup G) (hMB : M ≤ B)
    (m : B →* M) (hm : Continuous m)
    (hret : ∀ x : M, m (Subgroup.inclusion hMB x) = x)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (logA : B →* Multiplicative (V)) :
    let dq := LieGroups.homLieHom (I := Ihat) (J := I) q hd.contMDiff
    let ahat := cartan.comap dq
    ∃ (mhat : B.comap q →* M.comap q) (eA : ahat ≃ₗ[ℝ] V)
      (loghat : B.comap q →* Multiplicative ahat) (positive : Multiplicative (V) →* Ghat)
      (r : GroupLieAlgebra Ihat Ghat ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
      (cG : (ℂ ⊗[ℝ] GroupLieAlgebra Ihat Ghat) ≃ₗ⁅ℂ⁆
        (ℂ ⊗[ℝ] GroupLieAlgebra I G)),
      Continuous mhat ∧
      (∀ x : M.comap q, mhat (Subgroup.inclusion (Subgroup.comap_mono hMB) x) = x) ∧
      (∀ b, q.subgroupComap M (mhat b) = m (q.subgroupComap B b)) ∧
      (∀ X : ahat, dq (X : GroupLieAlgebra Ihat Ghat) = (c0.symm (eA X) : GroupLieAlgebra I G)) ∧
      ContMDiff 𝓘(ℝ, V) Ihat ∞ (fun X ↦ positive (Multiplicative.ofAdd X)) ∧
      Function.Injective positive ∧
      (∀ X, q (positive (Multiplicative.ofAdd X)) =
        positive0 (Multiplicative.ofAdd X)) ∧
      (∀ b, eA (loghat b).toAdd = (logA (q.subgroupComap B b)).toAdd) ∧
      (∀ b, lieGroupExp (I := Ihat) ((loghat b).toAdd : GroupLieAlgebra Ihat Ghat) =
        positive (logA (q.subgroupComap B b))) ∧
      (∀ X, r X = LieGroups.homLieDifferential (I := Ihat) (J := I) q X) ∧
      (∀ X, cG X = TensorProduct.map LinearMap.id
        (LieGroups.homLieDifferential (I := Ihat) (J := I) q).toLinearMap X) ∧
      (∀ z X, cG (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] r X) ∧
      ∀ (positiveRoots : Finset (V →ₗ[ℝ] ℝ)) (ν : V →ₗ[ℝ] ℂ),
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
    exists_normalizedPrincipalSeries_covering_of_positiveCartan (W := ℂ)
      Ihat I q hq hqs hd cartan c0 positive0 hpositive0 hpositiveExp
      B K M hMB m hm hret logA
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
    exact (e.apply_symm_apply (dQ X f)).trans
      ((congrArg (dQ X) (e.apply_symm_apply f)).symm.trans
        (hLieForward X (e.symm f)).symm)
  have hDhat :=
    (hasDistinguishedJointTypeSubquotient_trivial_iff_of_surjective_intertwining_equiv
      Q.toRepresentation dQ P.toRepresentation dP (q.subgroupComap K) hqK
      cG.toLieHom cG.surjective e.symm hLieInverse).mpr hDbase
  have hU := isUnitarizableDistinguishedConstituent_iff_of_surjective_real_intertwining_equiv
    Q.toRepresentation dQ P.toRepresentation dP (q.subgroupComap K) hqK
    r cG hctmul e.symm hLieInverse hDbase
  exact ⟨e, he, hLieForward, hDhat, hU⟩

end Langlands.RealCoveringGroups

import Lean
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PositiveCartanCoveringSphericalSeries

/-!
# Original complementary-series sets in positive Cartan coordinates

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

local instance positiveComplementaryFamilyRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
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
/-- The two literal original spherical complementary-series sets agree
under the dual of the constructed actual covering Cartan equivalence.
The target has its own Cartan parameter space and original real actions;
its distinguished constituent exists for every target parameter.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_sphericalComplementarySeries_covering_preimage_eq_of_positiveCartan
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
    (logA : B →* Multiplicative (V))
    (positiveRoots : Finset (V →ₗ[ℝ] ℝ))
    (hD : ∀ ν : V →ₗ[ℝ] ℂ,
      let P := normalizedPrincipalSeries I B K m logA
        (Representation.trivial ℂ M ℂ) positiveRoots ν
      let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
      HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K ℂ)
        P.toRepresentation (normalizedPrincipalSeriesLieAction I B K m logA
          (Representation.trivial ℂ M ℂ) positiveRoots ν)) :
    let dq := LieGroups.homLieHom (I := Ihat) (J := I) q hd.contMDiff
    let ahat := cartan.comap dq
    ∃ (mhat : B.comap q →* M.comap q) (eA : ahat ≃ₗ[ℝ] V)
      (loghat : B.comap q →* Multiplicative ahat),
      Continuous mhat ∧
      (∀ x : M.comap q, mhat (Subgroup.inclusion (Subgroup.comap_mono hMB) x) = x) ∧
      (∀ b, q.subgroupComap M (mhat b) = m (q.subgroupComap B b)) ∧
      (∀ X : ahat, dq (X : GroupLieAlgebra Ihat Ghat) = (c0.symm (eA X) : GroupLieAlgebra I G)) ∧
      (∀ b, eA (loghat b).toAdd = (logA (q.subgroupComap B b)).toAdd) ∧
      let positiveRootsHat := positiveRoots.image (fun α ↦ α.comp eA.toLinearMap)
      let P := fun ν : V →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries I B K m logA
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
        (fun ν : V →ₗ[ℝ] ℂ ↦ ν.comp eA.toLinearMap) ⁻¹'
          distinguishedComplementarySeries (Representation.trivial ℂ (K.comap q) ℂ)
            (fun η ↦ (Q η).toRepresentation)
            (fun η ↦ normalizedPrincipalSeriesLieAction Ihat (B.comap q) (K.comap q)
              mhat loghat (Representation.trivial ℂ (M.comap q) ℂ) positiveRootsHat η) := by
  obtain ⟨mhat, eA, loghat, positive, r, cG, hmc, hfix, hcomm, heA, ha, hinj,
      hqa, hlog, hexp, hr, hcG, hctmul, hcover⟩ :=
    exists_sphericalPrincipalSeries_covering_comparison_of_positiveCartan
      Ihat I q hq hqs hd cartan c0 positive0 hpositive0 hpositiveExp
      B K M hMB m hm hret logA
  refine ⟨mhat, eA, loghat, hmc, hfix, hcomm, heA, hlog, ?_, ?_⟩
  · intro η
    let ν := η.comp eA.symm.toLinearMap
    obtain ⟨_, _, _, hDhat, _⟩ := hcover positiveRoots ν (hD ν)
    have hν : ν.comp eA.toLinearMap = η := by
      apply LinearMap.ext
      intro X
      exact congrArg η (eA.symm_apply_apply X)
    rw [← hν]
    exact hDhat
  · ext ν
    obtain ⟨_, _, _, _, hU⟩ := hcover positiveRoots ν (hD ν)
    exact hU.symm

end Langlands.RealCoveringGroups

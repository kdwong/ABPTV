import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPositiveCartanCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringInducingProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeriesPullback

/-!
# Normalized principal series in original positive Cartan coordinates

The original Cartan subalgebra, its original coordinates and its actual
positive exponential are retained. The full disconnected torus need not
lie in the base group. The target uses its own original Cartan dual and
original compact and real Lie algebra actions.

`Multiplicative` writes additive Cartan coordinates as group homomorphisms.
This file belongs to `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped Classical ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance positiveFamilyRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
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
theorem exists_normalizedPrincipalSeries_covering_of_positiveCartan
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
    let d := LieGroups.homLieHom (I := Ihat) (J := I) q hd.contMDiff
    let ahat := cartan.comap d
    ∃ (mhat : B.comap q →* M.comap q) (eA : ahat ≃ₗ[ℝ] V)
      (loghat : B.comap q →* Multiplicative ahat) (a : Multiplicative (V) →* Ghat),
      Continuous mhat ∧
      (∀ x : M.comap q, mhat (Subgroup.inclusion (Subgroup.comap_mono hMB) x) = x) ∧
      (∀ b, q.subgroupComap M (mhat b) = m (q.subgroupComap B b)) ∧
      (∀ X : ahat, d (X : GroupLieAlgebra Ihat Ghat) = (c0.symm (eA X) : GroupLieAlgebra I G)) ∧
      ContMDiff 𝓘(ℝ, V) Ihat ∞ (fun X ↦ a (Multiplicative.ofAdd X)) ∧
      Function.Injective a ∧
      (∀ X, q (a (Multiplicative.ofAdd X)) = positive0 (Multiplicative.ofAdd X)) ∧
      (∀ b, eA (loghat b).toAdd = (logA (q.subgroupComap B b)).toAdd) ∧
      (∀ b, lieGroupExp (I := Ihat) ((loghat b).toAdd : GroupLieAlgebra Ihat Ghat) =
        a (logA (q.subgroupComap B b))) ∧
      ∀ (δ : Representation ℂ M W) (positiveRoots : Finset (V →ₗ[ℝ] ℝ))
        (ν : V →ₗ[ℝ] ℂ),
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
    exists_covering_positiveCartan_logarithm Ihat I q hq hd
      cartan c0 positive0 hpositive0 hpositiveExp B logA
  refine ⟨mhat, eA, loghat, a, hmc, hfix, hcomm, heA, ha, hinj, hqa, hlog, hexp, ?_⟩
  intro δ positiveRoots ν
  exact exists_equiv_normalizedPrincipalSeries_pullback_of_cartan_maps
    Ihat I q hqs hd B K (q.subgroupComap M) mhat m loghat logA eA hcomm hlog
    δ positiveRoots ν

end Langlands.RealCoveringGroups

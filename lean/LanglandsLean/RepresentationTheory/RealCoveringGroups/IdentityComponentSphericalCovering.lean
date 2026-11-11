import LanglandsLean.RepresentationTheory.RealCoveringGroups.IdentityComponentSphericalCoveringData

/-!
# Coverings of the actual identity-component spherical family

The original restricted retraction, logarithm, positive Cartan and
parameter space supply the base family. The covering family uses its
own actual inverse-image Cartan and original real infinitesimal action.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped Classical ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup
attribute [local instance 100] LieRing.ofAssociativeRing

local instance identityComponentCoveringRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- The actual original identity-component family and the actual covering
family have equal complementary-series sets under the dual Cartan map.
The source constituent hypothesis is supplied by the original
identity-component restriction theorem, uniformly in the parameter.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_identityComponent_sphericalComplementarySeries_covering :
    ∀
    {E EK Ehat Hhat G Ghat V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [CompleteSpace Ehat]
    [FiniteDimensional ℝ Ehat] [TopologicalSpace Hhat]
    (Ihat : ModelWithCorners ℝ Ehat Hhat)
    [Group Ghat] [TopologicalSpace Ghat] [ChartedSpace Hhat Ghat]
    [LieGroup Ihat ∞ Ghat] [BoundarylessManifold Ihat Ghat] [T2Space Ghat]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B K M : Subgroup G) [CompactSpace K]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (hMB : M ≤ B) (m : B →* M) (hm : Continuous m)
    (hret : ∀ x : M, m (Subgroup.inclusion hMB x) = x)
    (hmcomp : ∀ b : B, (b : G) ∈ Subgroup.connectedComponentOfOne G →
      (m b : G) ∈ Subgroup.connectedComponentOfOne G)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (logA : B →* Multiplicative V)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) (c : a ≃ₗ[ℝ] V)
    (positive : Multiplicative V →* G) (hpositive : Function.Injective positive)
    (hexp : ∀ X : V, positive (Multiplicative.ofAdd X) =
      lieGroupExp (I := 𝓘(ℝ, E)) (c.symm X : GroupLieAlgebra 𝓘(ℝ, E) G))
    (positiveRoots : Finset (V →ₗ[ℝ] ℝ))
    (hrestriction : ∀ ν : V →ₗ[ℝ] ℂ,
      HasSphericalDistinguishedPrincipalSeriesRestriction (EG := E) (EK := EK)
        B K M m logA (Representation.trivial ℂ M ℂ)
        (Representation.trivial ℂ K ℂ) positiveRoots ν),
    let I := 𝓘(ℝ, E)
    let S := Subgroup.connectedComponentOfOne G
    let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
    let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
    let O : TopologicalSpace.Opens G := ⟨(S : Set G), isOpen_connectedComponent⟩
    let hs : ContMDiff I I ∞ (S.subtype : S → G) := contMDiff_subtype_val (U := O)
    let di := LieGroups.homLieHom (I := I) (J := I) S.subtype hs
    let a₀ := a.comap di
    let B₀ := B.comap S.subtype
    let K₀ := K.comap S.subtype
    let M₀ := M.comap S.subtype
    let j := S.subtype.subgroupComap B
    ∀ (q : Ghat →* S) (hq : IsCoveringMap (q : Ghat → S))
      (hqs : Function.Surjective q) (hd : IsLocalDiffeomorph Ihat I ∞ q),
      let dq := LieGroups.homLieHom (I := Ihat) (J := I) q hd.contMDiff
      let ahat := a₀.comap dq
      ∃ (m₀ : B₀ →* M₀) (c₀ : a₀ ≃ₗ[ℝ] V)
        (mhat : B₀.comap q →* M₀.comap q) (eA : ahat ≃ₗ[ℝ] V)
        (loghat : B₀.comap q →* Multiplicative ahat),
        Continuous m₀ ∧
        (∀ b : B₀, (((m₀ b : M₀) : S) : G) = (m (j b) : G)) ∧
        (∀ X : a₀, di (X : GroupLieAlgebra I S) =
          (c.symm (c₀ X) : GroupLieAlgebra I G)) ∧
        Continuous mhat ∧
        (∀ x : M₀.comap q,
          mhat (Subgroup.inclusion (Subgroup.comap_mono (Subgroup.comap_mono hMB)) x) = x) ∧
        (∀ b, q.subgroupComap M₀ (mhat b) = m₀ (q.subgroupComap B₀ b)) ∧
        (∀ X : ahat, dq (X : GroupLieAlgebra Ihat Ghat) =
          (c₀.symm (eA X) : GroupLieAlgebra I S)) ∧
        (∀ b, eA (loghat b).toAdd =
          (logA (j (q.subgroupComap B₀ b))).toAdd) ∧
        let positiveRootsHat := positiveRoots.image (fun α ↦ α.comp eA.toLinearMap)
        let P := fun ν : V →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries I B₀ K₀ m₀
          (logA.comp j) (Representation.trivial ℂ M₀ ℂ) positiveRoots ν
        let : ∀ ν, AddCommGroup (P ν).toSubmodule :=
          fun ν ↦ Submodule.addCommGroup (R := ℂ) (P ν).toSubmodule
        let Q := fun η : ahat →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries Ihat
          (B₀.comap q) (K₀.comap q) mhat loghat
          (Representation.trivial ℂ (M₀.comap q) ℂ) positiveRootsHat η
        let : ∀ η, AddCommGroup (Q η).toSubmodule :=
          fun η ↦ Submodule.addCommGroup (R := ℂ) (Q η).toSubmodule
        (∀ η, HasDistinguishedJointTypeSubquotient
          (Representation.trivial ℂ (K₀.comap q) ℂ) (Q η).toRepresentation
          (normalizedPrincipalSeriesLieAction Ihat (B₀.comap q) (K₀.comap q)
            mhat loghat (Representation.trivial ℂ (M₀.comap q) ℂ) positiveRootsHat η)) ∧
        distinguishedComplementarySeries (Representation.trivial ℂ K₀ ℂ)
            (fun ν ↦ (P ν).toRepresentation)
            (fun ν ↦ normalizedPrincipalSeriesLieAction I B₀ K₀ m₀ (logA.comp j)
              (Representation.trivial ℂ M₀ ℂ) positiveRoots ν) =
          (fun ν : V →ₗ[ℝ] ℂ ↦ ν.comp eA.toLinearMap) ⁻¹'
            distinguishedComplementarySeries (Representation.trivial ℂ (K₀.comap q) ℂ)
              (fun η ↦ (Q η).toRepresentation)
              (fun η ↦ normalizedPrincipalSeriesLieAction Ihat (B₀.comap q) (K₀.comap q)
                mhat loghat (Representation.trivial ℂ (M₀.comap q) ℂ) positiveRootsHat η) := by
  intro E EK Ehat Hhat G Ghat V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ihat _ _ _ _ _ _ _ _ _ B K M _ _ _ _ _
  intro _ hMB m hm hret hmcomp _ _ logA a c positive hpositive hexp positiveRoots hrestriction
  dsimp only
  let I := 𝓘(ℝ, E)
  let S := Subgroup.connectedComponentOfOne G
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
  let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
  let B₀ := B.comap S.subtype
  let K₀ := K.comap S.subtype
  let M₀ := M.comap S.subtype
  let j := S.subtype.subgroupComap B
  intro q hq hqs hd
  obtain ⟨m₀, _, c₀, positive₀, hm₀, hpoint₀, hret₀, _, hsim, hloc,
      hc₀, _, hi₀, hexp₀, hD₀⟩ :=
    exists_identityComponent_spherical_covering_data B K M hMB m hm hret hmcomp
      logA a c positive hpositive hexp positiveRoots hrestriction
  let : SimplyConnectedSpace m₀.ker := hsim
  let : LocallyPathConnectedSpace m₀.ker := hloc
  obtain ⟨mhat, eA, loghat, hmhat, hfix, hcomm, heA, hlog, hDhat, hCS⟩ :=
    exists_sphericalComplementarySeries_covering_preimage_eq_of_positiveCartan
      Ihat I q hq hqs hd _ c₀ positive₀ hi₀ hexp₀
      B₀ K₀ M₀ (Subgroup.comap_mono hMB) m₀ hm₀ hret₀ (logA.comp j)
      positiveRoots hD₀
  exact ⟨m₀, c₀, mhat, eA, loghat, hm₀, hpoint₀, hc₀,
    hmhat, hfix, hcomm, heA, hlog, hDhat, hCS⟩

end Langlands.RealCoveringGroups

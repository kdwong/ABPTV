import LanglandsLean.RepresentationTheory.RealCoveringGroups.FullSphericalCoveringComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalNormalizationComplementarySeries

/-!
# The actual covering family in the original base Cartan coordinates

The actual inverse-image Cartan family and its original coordinate map
are retained. The normalization theorem identifies it with the original
base-coordinate realization on the same actual covering group and
subgroups, using the literal pulled-back original logarithm.

`Multiplicative V` denotes the additive original Cartan coordinates.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped Classical ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup
attribute [local instance 100] LieRing.ofAssociativeRing

local instance fullSphericalCoordinateRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- The actual original covering-Cartan family has an equivalent
realization in the original base coordinates. The actual covering
Cartan and logarithm remain explicit conclusions. The base-coordinate
complementary-series equality is literal, with no parameter change.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_full_spherical_covering_family_in_original_coordinates :
    ∀
    {EG EK EE HE G E V : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE]
    [FiniteDimensional ℝ EE] [TopologicalSpace HE]
    (IE : ModelWithCorners ℝ EE HE)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [Group E] [TopologicalSpace E] [ChartedSpace HE E] [LieGroup IE ∞ E]
    [BoundarylessManifold IE E] [T2Space E]
    (B K M : Subgroup G) [CompactSpace K]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (hMB : M ≤ B) (m : B →* M) (hm : Continuous m)
    (hret : ∀ x : M, m (Subgroup.inclusion hMB x) = x)
    (hmcomp : ∀ b : B, (b : G) ∈ Subgroup.connectedComponentOfOne G →
      (m b : G) ∈ Subgroup.connectedComponentOfOne G)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (logA : B →* Multiplicative V)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) (c : a ≃ₗ[ℝ] V)
    (positive : Multiplicative V →* G) (hpositive : Function.Injective positive)
    (hexp : ∀ X : V, positive (Multiplicative.ofAdd X) =
      lieGroupExp (I := 𝓘(ℝ, EG)) (c.symm X : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (roots : Finset (V →ₗ[ℝ] ℝ))
    (hrestriction : ∀ ν : V →ₗ[ℝ] ℂ,
      HasSphericalDistinguishedPrincipalSeriesRestriction (EG := EG) (EK := EK)
        B K M m logA (Representation.trivial ℂ M ℂ)
          (Representation.trivial ℂ K ℂ) roots ν),
    let I := 𝓘(ℝ, EG)
    let S := Subgroup.connectedComponentOfOne G
    let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace EG G
    let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
    let O : TopologicalSpace.Opens G := ⟨(S : Set G), isOpen_connectedComponent⟩
    let hs : ContMDiff I I ∞ (S.subtype : S → G) := contMDiff_subtype_val (U := O)
    let a₀ := a.comap (LieGroups.homLieHom S.subtype hs)
    let B₀ := B.comap S.subtype
    let K₀ := K.comap S.subtype
    let M₀ := M.comap S.subtype
    let j := S.subtype.subgroupComap B
    ∀ (q : E →* S) (hq : IsCoveringMap (q : E → S))
      (hqs : Function.Surjective q) (hd : IsLocalDiffeomorph IE I ∞ q),
      let ahat := a₀.comap (LieGroups.homLieHom q hd.contMDiff)
      let Pambient := S.subtype.comp q
      let qB := j.comp (q.subgroupComap B₀)
      ∃ (m₀ : B₀ →* M₀) (c₀ : a₀ ≃ₗ[ℝ] V)
        (mhat : B₀.comap q →* M₀.comap q) (A : ahat ≃ₗ[ℝ] V)
        (loghat : B₀.comap q →* Multiplicative ahat),
        Continuous mhat ∧
        (∀ x : M₀.comap q,
          mhat (Subgroup.inclusion (Subgroup.comap_mono (Subgroup.comap_mono hMB)) x) = x) ∧
        (∀ b, q.subgroupComap M₀ (mhat b) = m₀ (q.subgroupComap B₀ b)) ∧
        (∀ X : ahat, LieGroups.homLieDifferential (I := IE) (J := I) Pambient
          (X : GroupLieAlgebra IE E) = (c.symm (A X) : GroupLieAlgebra I G)) ∧
        (∀ b, A (loghat b).toAdd = (logA (qB b)).toAdd) ∧
        let rootsHat := roots.image (fun α ↦ α.comp A.toLinearMap)
        let Phat := fun η : ahat →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries IE
          (B₀.comap q) (K₀.comap q) mhat loghat
          (Representation.trivial ℂ (M₀.comap q) ℂ) rootsHat η
        let Pcoord := fun ν : V →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries IE
          (B₀.comap q) (K₀.comap q) mhat (logA.comp qB)
          (Representation.trivial ℂ (M₀.comap q) ℂ) roots ν
        let P := fun ν : V →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries I B K m logA
          (Representation.trivial ℂ M ℂ) roots ν
        let : ∀ η, AddCommGroup (Phat η).toSubmodule :=
          fun η ↦ Submodule.addCommGroup (R := ℂ) (Phat η).toSubmodule
        let : ∀ ν, AddCommGroup (Pcoord ν).toSubmodule :=
          fun ν ↦ Submodule.addCommGroup (R := ℂ) (Pcoord ν).toSubmodule
        let : ∀ ν, AddCommGroup (P ν).toSubmodule :=
          fun ν ↦ Submodule.addCommGroup (R := ℂ) (P ν).toSubmodule
        (∀ η, HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ (K₀.comap q) ℂ)
          (Phat η).toRepresentation (normalizedPrincipalSeriesLieAction IE
            (B₀.comap q) (K₀.comap q) mhat loghat
            (Representation.trivial ℂ (M₀.comap q) ℂ) rootsHat η)) ∧
        (∀ ν, HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ (K₀.comap q) ℂ)
          (Pcoord ν).toRepresentation (normalizedPrincipalSeriesLieAction IE
            (B₀.comap q) (K₀.comap q) mhat (logA.comp qB)
            (Representation.trivial ℂ (M₀.comap q) ℂ) roots ν)) ∧
        distinguishedComplementarySeries (Representation.trivial ℂ K ℂ)
            (fun ν ↦ (P ν).toRepresentation)
            (fun ν ↦ normalizedPrincipalSeriesLieAction I B K m logA
              (Representation.trivial ℂ M ℂ) roots ν) =
          distinguishedComplementarySeries (Representation.trivial ℂ (K₀.comap q) ℂ)
            (fun ν ↦ (Pcoord ν).toRepresentation)
            (fun ν ↦ normalizedPrincipalSeriesLieAction IE
              (B₀.comap q) (K₀.comap q) mhat (logA.comp qB)
              (Representation.trivial ℂ (M₀.comap q) ℂ) roots ν) := by
  intro EG EK EE HE G E V _ _ _ _ _ _ _ _ _ _ _ _ IE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B K M _ _ _ hMB m
  intro hm hret hmcomp _ _ logA a c positive hpositive hexp roots hrestriction
  dsimp only
  let I := 𝓘(ℝ, EG)
  let S := Subgroup.connectedComponentOfOne G
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace EG G
  let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
  let B₀ := B.comap S.subtype
  let K₀ := K.comap S.subtype
  let M₀ := M.comap S.subtype
  let j := S.subtype.subgroupComap B
  intro q hq hqs hd
  obtain ⟨m₀, c₀, mhat, A, loghat, hm₀, hpoint, hmhat, hfix,
      hcomm, hA, hlog, hDhat, hCS⟩ :=
    exists_full_sphericalComplementarySeries_identityComponent_covering IE
      B K M hMB m hm hret hmcomp logA a c positive hpositive hexp roots hrestriction
        q hq hqs hd
  let qB := j.comp (q.subgroupComap B₀)
  let logCoord := logA.comp qB
  let rootsHat := roots.image (fun α ↦ α.comp A.toLinearMap)
  have hlogInverse (b : B₀.comap q) : A.symm (logCoord b).toAdd = (loghat b).toAdd := by
    apply A.injective
    rw [A.apply_symm_apply, hlog]
    rfl
  obtain ⟨hDcoord, hnorm⟩ := sphericalComplementarySeries_preimage_eq_of_equal_logarithms
    IE (B₀.comap q) (K₀.comap q) mhat mhat loghat logCoord A.symm
      hlogInverse rootsHat hDhat
  have hrootsInverse : rootsHat.image (fun α ↦ α.comp A.symm.toLinearMap) = roots := by
    rw [Finset.image_image]
    dsimp only [Function.comp_def]
    have hfun : (fun α : V →ₗ[ℝ] ℝ ↦
        (α.comp A.toLinearMap).comp A.symm.toLinearMap) = id := by
      funext α
      ext X
      exact congrArg α (A.apply_symm_apply X)
    rw [hfun, Finset.image_id]
  rw [hrootsInverse] at hDcoord hnorm
  refine ⟨m₀, c₀, mhat, A, loghat, hmhat, hfix, hcomm,
    hA, hlog, hDhat, hDcoord, ?_⟩
  ext ν
  rw [hCS]
  simp only [Set.mem_preimage]
  rw [hnorm]
  simp only [Set.mem_preimage]
  have hparameter : (ν.comp A.toLinearMap).comp A.symm.toLinearMap = ν := by
    ext X
    exact congrArg ν (A.apply_symm_apply X)
  rw [hparameter]

end Langlands.RealCoveringGroups

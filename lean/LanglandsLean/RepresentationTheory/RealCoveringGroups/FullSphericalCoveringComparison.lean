import LanglandsLean.RepresentationTheory.RealCoveringGroups.IdentityComponentSphericalCovering
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ScalarSphericalComplementarySeries

/-!
# The full original spherical family and its actual component cover

The canonical original component equality and the actual covering
equality use the same restricted finite retraction, determined by its
actual ambient values. Their composition starts from the original full
possibly disconnected group and retains its own spherical family.

`Multiplicative V` denotes the additive original Cartan coordinates.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped Classical ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup
attribute [local instance 100] LieRing.ofAssociativeRing

local instance fullSphericalCoveringRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- The original full spherical complementary-series set is the exact
dual-Cartan preimage of the original covering spherical set. All maps
are the actual original restrictions and lifts, uniform in the parameter.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_full_sphericalComplementarySeries_identityComponent_covering :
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
    let di := LieGroups.homLieHom (I := I) (J := I) S.subtype hs
    let a₀ := a.comap di
    let B₀ := B.comap S.subtype
    let K₀ := K.comap S.subtype
    let M₀ := M.comap S.subtype
    let j := S.subtype.subgroupComap B
    ∀ (q : E →* S) (hq : IsCoveringMap (q : E → S))
      (hqs : Function.Surjective q) (hd : IsLocalDiffeomorph IE I ∞ q),
      let dq := LieGroups.homLieHom (I := IE) (J := I) q hd.contMDiff
      let ahat := a₀.comap dq
      let Pambient := S.subtype.comp q
      ∃ (m₀ : B₀ →* M₀) (c₀ : a₀ ≃ₗ[ℝ] V)
        (mhat : B₀.comap q →* M₀.comap q) (A : ahat ≃ₗ[ℝ] V)
        (loghat : B₀.comap q →* Multiplicative ahat),
        Continuous m₀ ∧
        (∀ b : B₀, (((m₀ b : M₀) : S) : G) = (m (j b) : G)) ∧
        Continuous mhat ∧
        (∀ x : M₀.comap q,
          mhat (Subgroup.inclusion (Subgroup.comap_mono (Subgroup.comap_mono hMB)) x) = x) ∧
        (∀ b, q.subgroupComap M₀ (mhat b) = m₀ (q.subgroupComap B₀ b)) ∧
        (∀ X : ahat, LieGroups.homLieDifferential (I := IE) (J := I) Pambient
          (X : GroupLieAlgebra IE E) = (c.symm (A X) : GroupLieAlgebra I G)) ∧
        (∀ b, A (loghat b).toAdd = (logA (j (q.subgroupComap B₀ b))).toAdd) ∧
        let rootsHat := roots.image (fun α ↦ α.comp A.toLinearMap)
        let P := fun ν : V →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries I B K m logA
          (Representation.trivial ℂ M ℂ) roots ν
        let Q := fun η : ahat →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries IE
          (B₀.comap q) (K₀.comap q) mhat loghat
          (Representation.trivial ℂ (M₀.comap q) ℂ) rootsHat η
        let : ∀ ν, AddCommGroup (P ν).toSubmodule :=
          fun ν ↦ Submodule.addCommGroup (R := ℂ) (P ν).toSubmodule
        let : ∀ η, AddCommGroup (Q η).toSubmodule :=
          fun η ↦ Submodule.addCommGroup (R := ℂ) (Q η).toSubmodule
        (∀ η, HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ (K₀.comap q) ℂ)
          (Q η).toRepresentation (normalizedPrincipalSeriesLieAction IE
            (B₀.comap q) (K₀.comap q) mhat loghat
            (Representation.trivial ℂ (M₀.comap q) ℂ) rootsHat η)) ∧
        distinguishedComplementarySeries (Representation.trivial ℂ K ℂ)
            (fun ν ↦ (P ν).toRepresentation)
            (fun ν ↦ normalizedPrincipalSeriesLieAction I B K m logA
              (Representation.trivial ℂ M ℂ) roots ν) =
          (fun ν : V →ₗ[ℝ] ℂ ↦ ν.comp A.toLinearMap) ⁻¹'
            distinguishedComplementarySeries (Representation.trivial ℂ (K₀.comap q) ℂ)
              (fun η ↦ (Q η).toRepresentation)
              (fun η ↦ normalizedPrincipalSeriesLieAction IE
                (B₀.comap q) (K₀.comap q) mhat loghat
                (Representation.trivial ℂ (M₀.comap q) ℂ) rootsHat η) := by
  intro EG EK EE HE G E V _ _ _ _ _ _ _ _ _ _ _ _ IE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B K M _ _ _ hMB m
  intro hm hret hmcomp _ _ logA a c positive hpositive hexp roots hrestriction
  dsimp only
  let I := 𝓘(ℝ, EG)
  let S := Subgroup.connectedComponentOfOne G
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace EG G
  let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
  let O : TopologicalSpace.Opens G := ⟨(S : Set G), isOpen_connectedComponent⟩
  have hs : ContMDiff I I ∞ (S.subtype : S → G) := contMDiff_subtype_val (U := O)
  intro q hq hqs hd
  obtain ⟨m₀, c₀, mhat, A, loghat, hm₀, hpoint, hc₀,
      hmhat, hfix, hcomm, hA, hlog, hDhat, hCScover⟩ :=
    exists_identityComponent_sphericalComplementarySeries_covering IE
      B K M hMB m hm hret hmcomp logA a c positive hpositive hexp roots hrestriction
        q hq hqs hd
  obtain ⟨m₁, hpoint₁, hCScomponent⟩ := exists_canonicalComplementarySeries_eq_of_distinguished
    B K M m logA (Representation.trivial ℂ M ℂ) (Representation.trivial ℂ K ℂ)
      roots hmcomp (fun _ ↦ rfl) hrestriction
  have hm : m₁ = m₀ := by
    apply MonoidHom.ext
    intro b
    apply Subtype.ext
    apply Subtype.ext
    exact (hpoint₁ b).trans (hpoint b).symm
  rw [hm] at hCScomponent
  have hAambient (X : (a.comap (LieGroups.homLieHom S.subtype hs)).comap
      (LieGroups.homLieHom q hd.contMDiff)) :
      LieGroups.homLieDifferential (I := IE) (J := I) (S.subtype.comp q)
        (X : GroupLieAlgebra IE E) = (c.symm (A X) : GroupLieAlgebra I G) := by
    rw [LieGroups.homLieDifferential_comp q S.subtype hd.contMDiff hs]
    change (LieGroups.homLieHom (I := I) (J := I) S.subtype hs)
      ((LieGroups.homLieHom (I := IE) (J := I) q hd.contMDiff) X) = _
    rw [hA X, hc₀, c₀.apply_symm_apply]
  exact ⟨m₀, c₀, mhat, A, loghat, hm₀, hpoint, hmhat,
    hfix, hcomm, hAambient, hlog, hDhat, hCScomponent.trans hCScover⟩

end Langlands.RealCoveringGroups

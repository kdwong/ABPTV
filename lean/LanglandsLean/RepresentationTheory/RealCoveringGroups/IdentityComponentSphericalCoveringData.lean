import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentCartanKernelTopology
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PositiveCartanOpenSubgroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CanonicalDistinguishedRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PositiveCartanCoveringComplementarySeries

/-!
# The original identity-component family as the base of a covering

The finite Cartan retraction, its kernel, and the positive Cartan are
restricted to the actual identity component. Distinguished constituents
are obtained from the original principal-series restriction theorem.
The choices of the restricted retraction and Cartan coordinates are
independent of the inducing parameter.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup
attribute [local instance 100] LieRing.ofAssociativeRing

local instance identitySphericalCoverRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- The same original identity-component retraction has simply connected
kernel, the same positive exponential coordinates, and distinguished
spherical constituents at every original parameter. The full torus is
not required to lie in the identity component.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_identityComponent_spherical_covering_data
    {E EK G V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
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
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (c : a ≃ₗ[ℝ] V) (positive : Multiplicative V →* G)
    (hpositive : Function.Injective positive)
    (hexp : ∀ X : V, positive (Multiplicative.ofAdd X) =
      lieGroupExp (I := 𝓘(ℝ, E)) (c.symm X : GroupLieAlgebra 𝓘(ℝ, E) G))
    (positiveRoots : Finset (V →ₗ[ℝ] ℝ))
    (hrestriction : ∀ ν : V →ₗ[ℝ] ℂ,
      HasSphericalDistinguishedPrincipalSeriesRestriction (EG := E) (EK := EK)
        B K M m logA (Representation.trivial ℂ M ℂ)
        (Representation.trivial ℂ K ℂ) positiveRoots ν) :
    let I := 𝓘(ℝ, E)
    let S := Subgroup.connectedComponentOfOne G
    let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
    let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
    let O : TopologicalSpace.Opens G := ⟨(S : Set G), isOpen_connectedComponent⟩
    let hs : ContMDiff I I ∞ (S.subtype : S → G) := contMDiff_subtype_val (U := O)
    let d := LieGroups.homLieHom (I := I) (J := I) S.subtype hs
    let a₀ := a.comap d
    let B₀ := B.comap S.subtype
    let K₀ := K.comap S.subtype
    let M₀ := M.comap S.subtype
    let j := S.subtype.subgroupComap B
    ∃ (m₀ : B₀ →* M₀) (eN : m₀.ker ≃ₜ m.ker)
      (c₀ : a₀ ≃ₗ[ℝ] V) (positive₀ : Multiplicative V →* S),
      Continuous m₀ ∧
      (∀ b : B₀, (((m₀ b : M₀) : S) : G) = (m (j b) : G)) ∧
      (∀ x : M₀, m₀ (Subgroup.inclusion (Subgroup.comap_mono hMB) x) = x) ∧
      (∀ x : m₀.ker, ((eN x : m.ker) : B) = j (x : B₀)) ∧
      SimplyConnectedSpace m₀.ker ∧ LocallyPathConnectedSpace m₀.ker ∧
      (∀ X : a₀, d (X : GroupLieAlgebra I S) =
        (c.symm (c₀ X) : GroupLieAlgebra I G)) ∧
      (∀ X, (positive₀ X : G) = positive X) ∧
      Function.Injective positive₀ ∧
      (∀ X : V, positive₀ (Multiplicative.ofAdd X) =
        lieGroupExp (I := I) (c₀.symm X : GroupLieAlgebra I S)) ∧
      ∀ ν : V →ₗ[ℝ] ℂ,
        let P₀ := normalizedPrincipalSeries I B₀ K₀ m₀ (logA.comp j)
          (Representation.trivial ℂ M₀ ℂ) positiveRoots ν
        let : AddCommGroup P₀.toSubmodule :=
          Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
        HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K₀ ℂ)
          P₀.toRepresentation (normalizedPrincipalSeriesLieAction I B₀ K₀ m₀
            (logA.comp j) (Representation.trivial ℂ M₀ ℂ) positiveRoots ν) := by
  dsimp only
  let I := 𝓘(ℝ, E)
  let S := Subgroup.connectedComponentOfOne G
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
  let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
  let O : TopologicalSpace.Opens G := ⟨(S : Set G), isOpen_connectedComponent⟩
  let hs : ContMDiff I I ∞ (S.subtype : S → G) := contMDiff_subtype_val (U := O)
  let d := LieGroups.homLieHom (I := I) (J := I) S.subtype hs
  let a₀ := a.comap d
  let B₀ := B.comap S.subtype
  let K₀ := K.comap S.subtype
  let M₀ := M.comap S.subtype
  let j := S.subtype.subgroupComap B
  obtain ⟨m₀, eN, hm₀, hpoint, hret₀, heN, hsim, hloc⟩ :=
    exists_componentCartan_projection_with_kernel_topology
      B M hMB m hm hret hmcomp
  obtain ⟨c₀, positive₀, hc₀, hpointPositive, hinj, hexp₀⟩ :=
    exists_positiveCartan_openSubgroup_coordinates I S a c positive hpositive
      (positiveCartan_range_le_connectedComponent I a c positive hexp) hexp
  refine ⟨m₀, eN, c₀, positive₀, hm₀, hpoint, hret₀, heN, hsim, hloc,
    hc₀, hpointPositive, hinj, hexp₀, ?_⟩
  intro ν
  obtain ⟨_, m₁, _, _, _, hm₁, _, _, _, _, _, _, hD, _, _⟩ :=
    exists_canonicalDistinguishedRestriction_of_distinguished B K M m logA
      (Representation.trivial ℂ M ℂ) (Representation.trivial ℂ K ℂ)
      positiveRoots ν hmcomp (fun _ ↦ rfl) (hrestriction ν)
  have hsame : m₁ = m₀ := by
    apply MonoidHom.ext
    intro b
    apply Subtype.ext
    apply Subtype.ext
    exact (hm₁ b).trans (hpoint b).symm
  cases hsame
  exact hD

end Langlands.RealCoveringGroups

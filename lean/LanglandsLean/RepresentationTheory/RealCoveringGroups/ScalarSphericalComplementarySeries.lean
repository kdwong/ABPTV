import LanglandsLean.RepresentationTheory.RealCoveringGroups.CanonicalComplementarySeries

/-!
# The original scalar and spherical families for the same inducing maps

Both original families restrict to the same literal identity-component
spherical family. Their restricted retractions agree by actual ambient
values, so no independently chosen normalization is substituted.

`Multiplicative A` denotes the additive original Cartan coordinates.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup
attribute [local instance 100] LieRing.ofAssociativeRing

local instance scalarSphericalComplementaryRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The original scalar and spherical complementary-series sets agree
for the same original inducing maps when both original restriction
assertions hold. The original scalar type is retained.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem scalarComplementarySeries_eq_spherical_of_same_inducing_maps
    {EG EK G A : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [AddCommGroup A] [Module ℝ A]
    (B K M : Subgroup G) [CompactSpace K]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M ℂ) (μ : Representation ℂ K ℂ)
    (roots : Finset (A →ₗ[ℝ] ℝ))
    (hmcomp : ∀ b : B, (b : G) ∈ Subgroup.connectedComponentOfOne G →
      (m b : G) ∈ Subgroup.connectedComponentOfOne G)
    (hμ : ∀ x : (Subgroup.connectedComponentOfOne G).comap K.subtype, μ (x : K) = 1)
    (hδ : ∀ ν : A →ₗ[ℝ] ℂ,
      HasSphericalDistinguishedPrincipalSeriesRestriction (EG := EG) (EK := EK)
        B K M m logA δ μ roots ν)
    (htriv : ∀ ν : A →ₗ[ℝ] ℂ,
      HasSphericalDistinguishedPrincipalSeriesRestriction (EG := EG) (EK := EK)
        B K M m logA (Representation.trivial ℂ M ℂ)
          (Representation.trivial ℂ K ℂ) roots ν) :
    let I := 𝓘(ℝ, EG)
    let P := fun ν : A →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries I B K m logA δ roots ν
    let Q := fun ν : A →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries I B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    let : ∀ ν, AddCommGroup (P ν).toSubmodule :=
      fun ν ↦ Submodule.addCommGroup (R := ℂ) (P ν).toSubmodule
    let : ∀ ν, AddCommGroup (Q ν).toSubmodule :=
      fun ν ↦ Submodule.addCommGroup (R := ℂ) (Q ν).toSubmodule
    distinguishedComplementarySeries μ (fun ν ↦ (P ν).toRepresentation)
        (fun ν ↦ normalizedPrincipalSeriesLieAction I B K m logA δ roots ν) =
      distinguishedComplementarySeries (Representation.trivial ℂ K ℂ)
        (fun ν ↦ (Q ν).toRepresentation)
        (fun ν ↦ normalizedPrincipalSeriesLieAction I B K m logA
          (Representation.trivial ℂ M ℂ) roots ν) := by
  dsimp only
  obtain ⟨m₀, hm₀, hCS⟩ := exists_canonicalComplementarySeries_eq_of_distinguished
    B K M m logA δ μ roots hmcomp hμ hδ
  obtain ⟨m₁, hm₁, hCSsph⟩ := exists_canonicalComplementarySeries_eq_of_distinguished
    B K M m logA (Representation.trivial ℂ M ℂ) (Representation.trivial ℂ K ℂ)
      roots hmcomp (fun _ ↦ rfl) htriv
  have hm : m₁ = m₀ := by
    apply MonoidHom.ext
    intro b
    apply Subtype.ext
    apply Subtype.ext
    exact (hm₁ b).trans (hm₀ b).symm
  rw [hm] at hCSsph
  exact hCS.trans hCSsph.symm

end Langlands.RealCoveringGroups

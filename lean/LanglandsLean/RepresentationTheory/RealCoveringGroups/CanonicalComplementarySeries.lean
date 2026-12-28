import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedConstituentActions
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanComponents
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CanonicalDistinguishedRestriction

/-!
# Literal complementary-series equality on the identity component

The actual restricted finite Cartan projection is chosen once and is unique
by its ambient values. The existing complementary-series definition is then
applied to the original normalized family and the literal canonical spherical
family, each with its own compact and real infinitesimal actions.

`Multiplicative A` writes the additive split logarithm multiplicatively.
-/

noncomputable section

open Topology
open scoped Manifold ContDiff LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup
attribute [local instance 100] LieRing.ofAssociativeRing


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The original distinguished family and the literal canonical spherical
family on the identity component have equal complementary-series sets.
The actual restricted finite projection is fixed once for all parameters;
both normalized families use their own compact and real infinitesimal actions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_canonicalComplementarySeries_eq_of_distinguished
    {EG EK G A : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [AddCommGroup A] [Module ℝ A]
    (B K M : Subgroup G) [CompactSpace K]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M ℂ) (μ : Representation ℂ K ℂ)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ))
    (hmS : ∀ b : B, (b : G) ∈ Subgroup.connectedComponentOfOne G →
      (m b : G) ∈ Subgroup.connectedComponentOfOne G)
    (hμ₀ : ∀ l : (Subgroup.connectedComponentOfOne G).comap K.subtype, μ (l : K) = 1)
    (h : ∀ ν : A →ₗ[ℝ] ℂ,
      HasSphericalDistinguishedPrincipalSeriesRestriction (EG := EG) (EK := EK)
        B K M m logA δ μ positiveRoots ν) :
    let I := 𝓘(ℝ, EG)
    let S := Subgroup.connectedComponentOfOne G
    let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace EG G
    let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
    let D := B.comap S.subtype
    let K₀ := K.comap S.subtype
    let M₀ := M.comap S.subtype
    let j := S.subtype.subgroupComap B
    let P := fun ν : A →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries I B K m logA δ positiveRoots ν
    let : ∀ ν, AddCommGroup (P ν).toSubmodule :=
      fun ν ↦ Submodule.addCommGroup (R := ℂ) (P ν).toSubmodule
    ∃ m₀ : D →* M₀,
      (∀ y : D, (((m₀ y : M₀) : S) : G) = (m (j y) : G)) ∧
      let P₀ := fun ν : A →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries I D K₀ m₀ (logA.comp j)
        (Representation.trivial ℂ M₀ ℂ) positiveRoots ν
      let : ∀ ν, AddCommGroup (P₀ ν).toSubmodule :=
        fun ν ↦ Submodule.addCommGroup (R := ℂ) (P₀ ν).toSubmodule
      distinguishedComplementarySeries μ (fun ν ↦ (P ν).toRepresentation)
          (fun ν ↦ normalizedPrincipalSeriesLieAction I B K m logA δ positiveRoots ν) =
        distinguishedComplementarySeries (Representation.trivial ℂ K₀ ℂ)
          (fun ν ↦ (P₀ ν).toRepresentation)
          (fun ν ↦ normalizedPrincipalSeriesLieAction I D K₀ m₀ (logA.comp j)
            (Representation.trivial ℂ M₀ ℂ) positiveRoots ν) := by
  dsimp only
  let I := 𝓘(ℝ, EG)
  let S := Subgroup.connectedComponentOfOne G
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace EG G
  let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
  let D := B.comap S.subtype
  let M₀ := M.comap S.subtype
  obtain ⟨_, m₀, _, _, _, hm₀, _⟩ :=
    exists_canonicalDistinguishedRestriction_of_distinguished B K M m logA δ μ
      positiveRoots 0 hmS hμ₀ (h 0)
  refine ⟨m₀, hm₀, ?_⟩
  ext ν
  obtain ⟨_, mν, _, _, _, hmν, _, _, _, _, _, _, _, _, hU⟩ :=
    exists_canonicalDistinguishedRestriction_of_distinguished B K M m logA δ μ
      positiveRoots ν hmS hμ₀ (h ν)
  have hm : mν = m₀ := by
    apply MonoidHom.ext
    intro y
    apply Subtype.ext
    apply Subtype.ext
    exact (hmν y).trans (hm₀ y).symm
  rw [hm] at hU
  exact hU

end Langlands.RealCoveringGroups

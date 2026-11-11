import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalHermitianPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieEquivalence

/-!
# The original Hermitian representation on the actual identity component

The action is the literal original restriction. Its actual inclusion
differential gives the Lie equivalence; the original continuous Cartan
automorphism gives adjoint stability within that identity component.
The full centre is retained.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup
  originalHermitianPullbackRegularity

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Literal restriction to the original identity component retains group
and actual differential faithfulness, adjoint stability and symmetry of
the full centre, through the actual open-subgroup inclusion differential.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_hermitian_identityComponent_properties
    {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ G V)
    (hρ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E)) hV ρ)
    (hinj : Function.Injective ρ)
    (hfaith : Function.Injective (finiteRepresentationDifferential hV ρ hρ))
    (θ : MulAut G) (hθ : Continuous θ)
    (hadj : ∀ g : G, (ρ g).adjoint = ρ (θ g⁻¹))
    (hsym : ∀ Z ∈ LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G),
      (finiteRepresentationDifferential hV ρ hρ Z).IsSymmetric)
    (hsum : (LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)).toSubmodule ⊔
      (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) 1).toSubmodule = ⊤) :
    let I := 𝓘(ℝ, E)
    let S := Subgroup.connectedComponentOfOne G
    let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
    let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
    ∃ (r : GroupLieAlgebra I S ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
      (hρ₀ : IsSmoothFiniteRepresentation (I := I) hV (ρ.comp S.subtype)),
      (∀ X, r X = LieGroups.homLieDifferential (I := I) (J := I) S.subtype X) ∧
      Function.Injective (ρ.comp S.subtype) ∧
      Function.Injective (finiteRepresentationDifferential hV (ρ.comp S.subtype) hρ₀) ∧
      (∀ g : S, ∃ h : S, ((ρ.comp S.subtype) g).adjoint = (ρ.comp S.subtype) h) ∧
      (∀ Z ∈ LieAlgebra.center ℝ (GroupLieAlgebra I S),
        (finiteRepresentationDifferential hV (ρ.comp S.subtype) hρ₀ Z).IsSymmetric) ∧
      (LieAlgebra.center ℝ (GroupLieAlgebra I S)).toSubmodule ⊔
        (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I S) 1).toSubmodule = ⊤ := by
  dsimp only
  let I := 𝓘(ℝ, E)
  let S := Subgroup.connectedComponentOfOne G
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
  let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
  let O : TopologicalSpace.Opens G := ⟨(S : Set G), isOpen_connectedComponent⟩
  have hsub : ContMDiff I I ∞ (S.subtype : S → G) := contMDiff_subtype_val (U := O)
  obtain ⟨r, _, hr, _, _⟩ := exists_real_complex_lieEquiv_openSubgroup I S
  have hρ₀ := hρ.comp S.subtype hsub
  obtain ⟨hfaith₀, hsym₀, _⟩ := original_finite_pullback_differential_properties
    I I hV ρ hρ S.subtype hsub r hr hfaith hsym
  refine ⟨r, hρ₀, hr, hinj.comp Subtype.val_injective, hfaith₀, ?_, hsym₀,
    center_sup_derived_toSubmodule_eq_top_of_lieEquiv r hsum⟩
  intro g
  have hy : θ ((g : G)⁻¹) ∈ S := by
    change θ ((g : G)⁻¹) ∈ connectedComponent (1 : G)
    have h := hθ.mapsTo_connectedComponent (1 : G) (S.inv_mem g.property)
    simpa only [map_one] using h
  exact ⟨⟨θ ((g : G)⁻¹), hy⟩, hadj (g : G)⟩

end Langlands.RealCoveringGroups

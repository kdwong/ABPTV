import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieRegularity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalFinitePullbackDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FullCentreLieEquivalence
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Original Hermitian actions under the actual differential equivalence

The differential compatibility is the proved chain rule for the original
orbit maps. The actual Lie equivalence transfers faithfulness and the
symmetry of every original central operator.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance originalHermitianPullbackRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨ENat.LEInfty.minSmoothness_le_infty⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The original pullback action retains differential faithfulness and
full central symmetry under an equivalence equal to the actual group-map
differential. Adjoint stability also transfers along a surjective map.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_finite_pullback_differential_properties
    {E H E' H' G G' V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [Group G'] [TopologicalSpace G'] [ChartedSpace H' G'] [LieGroup I' ∞ G']
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ G V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (p : G' →* G) (hp : ContMDiff I' I ∞ p)
    (r : GroupLieAlgebra I' G' ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (hr : ∀ X, r X = LieGroups.homLieDifferential (I := I') (J := I) p X)
    (hfaith : Function.Injective (finiteRepresentationDifferential hV ρ hρ))
    (hsym : ∀ Z ∈ LieAlgebra.center ℝ (GroupLieAlgebra I G),
      (finiteRepresentationDifferential hV ρ hρ Z).IsSymmetric) :
    Function.Injective (finiteRepresentationDifferential hV (ρ.comp p) (hρ.comp p hp)) ∧
      (∀ Z ∈ LieAlgebra.center ℝ (GroupLieAlgebra I' G'),
        (finiteRepresentationDifferential hV (ρ.comp p) (hρ.comp p hp) Z).IsSymmetric) ∧
      (Function.Surjective p →
        (∀ g : G, ∃ h : G, (ρ g).adjoint = ρ h) →
        ∀ g : G', ∃ h : G', ((ρ.comp p) g).adjoint = (ρ.comp p) h) := by
  have hd (X : GroupLieAlgebra I' G') :
      finiteRepresentationDifferential hV (ρ.comp p) (hρ.comp p hp) X =
        finiteRepresentationDifferential hV ρ hρ (r X) := by
    rw [finiteRepresentationDifferential_comp_hom I I' hV ρ hρ p hp X, ← hr]
  refine ⟨?_, ?_, ?_⟩
  · intro X Y hXY
    apply r.injective
    change r X = r Y
    apply hfaith
    simpa only [hd] using hXY
  · intro Z hZ
    rw [hd]
    exact hsym (r Z) (mem_center_of_surjective_lieHom r.toLieHom r.surjective Z hZ)
  · intro hpSurj hadj g
    obtain ⟨h, hh⟩ := hadj (p g)
    obtain ⟨h', hh'⟩ := hpSurj h
    refine ⟨h', ?_⟩
    change (ρ (p g)).adjoint = ρ (p h')
    rw [hh']
    exact hh

end Langlands.RealCoveringGroups

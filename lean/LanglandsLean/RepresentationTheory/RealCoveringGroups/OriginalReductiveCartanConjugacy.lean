import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalFixedReductiveCartanConjugacy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AmbientRootNormalization

/-!
# Inner conjugacy on the original reductive Lie algebra

The actual ambient exponential constructed from the original derived
ideal fixes the entire original centre. The derived intertwining
identity therefore extends to the original centre-plus-derived sum.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology LieAlgebra
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] originalCartanConjugacyFiniteDimension


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- Cartan involutions on the original reductive Lie algebra that negate
its full centre are intertwined by the actual adjoint action of an
original ambient exponential from the original derived ideal.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_inner_conjugates_reductive_cartanInvolutions
    {E H G A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (ρ : G →* Aˣ) (hρ : ContMDiff I 𝓘(ℝ, A) ∞ ρ)
    (hρd : Function.Injective (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, A)) ρ))
    [IsKilling ℝ (derivedSeries ℝ (GroupLieAlgebra I G) 1)]
    (θ₁ θ₂ : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (hθ₁ : IsCartanInvolution (derivedLieEquiv θ₁))
    (hθ₂ : IsCartanInvolution (derivedLieEquiv θ₂))
    (hZ₁ : ∀ Z ∈ center ℝ (GroupLieAlgebra I G), θ₁ Z = -Z)
    (hZ₂ : ∀ Z ∈ center ℝ (GroupLieAlgebra I G), θ₂ Z = -Z)
    (hsum : (center ℝ (GroupLieAlgebra I G)).toSubmodule ⊔
      (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule = ⊤) :
    let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    ∃ Y : derivedSeries ℝ (GroupLieAlgebra I G) 1,
      lieGroupExp (I := I) (Y : GroupLieAlgebra I G) ∈
        Subgroup.connectedComponentOfOne G ∧
      ∀ Z : GroupLieAlgebra I G,
        LieGroups.lieAdjoint (I := I)
            (lieGroupExp (I := I) (Y : GroupLieAlgebra I G)) (θ₂ Z) =
          θ₁ (LieGroups.lieAdjoint (I := I)
            (lieGroupExp (I := I) (Y : GroupLieAlgebra I G)) Z) := by
  obtain ⟨Y, hY, hθ, _⟩ :=
    exists_original_inner_conjugates_reductive_cartanInvolutions_fixing_common_negative
      I ρ hρ hρd θ₁ θ₂ hθ₁ hθ₂ hZ₁ hZ₂ hsum
  exact ⟨Y, hY, hθ⟩

end Langlands.RealCoveringGroups

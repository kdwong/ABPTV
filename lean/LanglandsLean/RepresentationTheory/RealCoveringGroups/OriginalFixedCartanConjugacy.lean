import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanInvolutionConjugacy

/-!
# Original Cartan conjugacy fixing the product fixed space

The same positive-eigenbasis inner logarithm and actual ambient exponential
retain every original ideal vector fixed by the product of the involutions.
The fixing property is derived from the original adjoint exponential formula.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology LieAlgebra
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] originalCartanConjugacyFiniteDimension


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The original conjugating ambient exponential also fixes every
original ideal vector fixed by the product of the two involutions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_inner_conjugates_cartanInvolutions_fixing_product
    {E H G A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (ρ : G →* Aˣ) (hρ : ContMDiff I 𝓘(ℝ, A) ∞ ρ)
    (hρd : Function.Injective (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, A)) ρ))
    (Q : LieIdeal ℝ (GroupLieAlgebra I G)) [LieAlgebra.IsKilling ℝ Q]
    (θ₁ θ₂ : Q ≃ₗ⁅ℝ⁆ Q)
    (hθ₁ : IsCartanInvolution θ₁) (hθ₂ : IsCartanInvolution θ₂) :
    let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    ∃ (Y : Q) (S : Q ≃ₗ⁅ℝ⁆ Q),
      lieGroupExp (I := I) (Y : GroupLieAlgebra I G) ∈
        Subgroup.connectedComponentOfOne G ∧
      (∀ Z : Q, (S Z : GroupLieAlgebra I G) =
        LieGroups.lieAdjoint (I := I)
          (lieGroupExp (I := I) (Y : GroupLieAlgebra I G)) (Z : GroupLieAlgebra I G)) ∧
      (∀ Z : Q, S (θ₂ Z) = θ₁ (S Z)) ∧
      ∀ Z : Q, θ₁ (θ₂ Z) = Z → S Z = Z := by
  exact exists_cartan_conjugator_fixing_product I ρ hρ hρd Q θ₁ θ₂ hθ₁ hθ₂

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteDifferential
import LieGroups.LinearLieAlgebra

/-!
# Compatibility of the normalized inducing action on the compact intersection

Home entry: `unitary_shimura.normalized_parabolic_inducing_action`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing


local instance normalizedCompactModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance normalizedCompactScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {L EL HL M EM HM V : Type*}
  [Group L] [TopologicalSpace L] [T2Space L]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [CompleteSpace EL] [FiniteDimensional ℝ EL]
  [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL} [ChartedSpace HL L] [LieGroup IL ∞ L]
  [Group M] [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [ChartedSpace HM M] [LieGroup IM ∞ M]
  [AddCommGroup V] [Module ℂ V]

local notation "𝔩" => GroupLieAlgebra IL L
local notation "𝔪" => GroupLieAlgebra IM M

set_option backward.isDefEq.respectTransparency false in
/-- The actual compact differential of a Harish-Chandra module is the
restriction of its ambient Lie algebra action.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem IsHarishChandraModule.smoothLocallyFiniteDifferential_eq
    {k : M →* L} {ρ : Representation ℂ M V}
    {σ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (h : IsHarishChandraModule (IG := IL) (IK := IM) k ρ σ) (X : 𝔪) :
    smoothLocallyFiniteDifferential h.isSmoothLocallyFinite X =
      σ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IM) (J := IL) k X) := by
  apply LinearMap.ext
  intro v
  obtain ⟨S, hv, hS, hs⟩ := h.isSmoothLocallyFinite v
  let w : S.toSubmodule := ⟨v, hv⟩
  change smoothLocallyFiniteDifferential h.isSmoothLocallyFinite X (w : V) =
    σ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IM) (J := IL) k X) (w : V)
  rw [smoothLocallyFiniteDifferential_apply_of_mem h.isSmoothLocallyFinite S hS hs]
  exact h.2.2.2.2.2.1 S hS hs w X

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalParabolicCompactLieAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedParabolicCompactCompatibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HalfModularCharacter

/-!
# The normalized Lie action on the compact realization

Home entry: `unitary_shimura.normalized_parabolic_inducing_action`.
-/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance normalizedOriginalModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance normalizedOriginalScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local instance normalizedOriginalRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation "Chart" F:arg => 𝓘(ℝ, F)

variable {G EG EB EP EK EC L EL M EM V R : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP] [FiniteDimensional ℝ EP]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [AddCommGroup V] [Module ℂ V]
  (B P K : Subgroup G)
  [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
  [ChartedSpace EP P] [LieGroup (Chart EP) ∞ P] [LocallyCompactSpace P] [SecondCountableTopology P]
  [ChartedSpace EK K] [LieGroup (Chart EK) ∞ K]
  [ChartedSpace EC ↥(P ⊓ K)] [LieGroup (Chart EC) ∞ ↥(P ⊓ K)] [CompactSpace ↥(P ⊓ K)]
  [Group L] [TopologicalSpace L] [T2Space L]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [CompleteSpace EL] [FiniteDimensional ℝ EL]
  [ChartedSpace EL L] [LieGroup (Chart EL) ∞ L]
  [Group M] [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM] [FiniteDimensional ℝ EM]
  [ChartedSpace EM M] [LieGroup (Chart EM) ∞ M]

local notation "𝔤" => GroupLieAlgebra (Chart EG) G
local notation "𝔭" => GroupLieAlgebra (Chart EP) P
local notation "𝔨" => GroupLieAlgebra (Chart EK) K
local notation "𝔩" => GroupLieAlgebra (Chart EL) L

private abbrev inclusionP := Subgroup.inclusion (show P ⊓ K ≤ P from inf_le_left)
private abbrev inclusionK := Subgroup.inclusion (show P ⊓ K ≤ K from inf_le_right)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The half-modular twist of a Levi Harish-Chandra module yields the
ambient Lie action in the compact realization with the prescribed
differential on the compact subgroup and evaluation on the parabolic.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem exists_originalNormalizedParabolicCompactLieAction
    (hBP : B ≤ P)
    (hP : ContMDiff (Chart EP) (Chart EG) ∞ P.subtype)
    (hK : ContMDiff (Chart EK) (Chart EG) ∞ K.subtype)
    (hC : ContMDiff (Chart EC) (Chart EG) ∞ (P ⊓ K).subtype)
    (hBK : Function.Surjective ((LieGroups.homLieDifferential (I := Chart EB) (J := Chart EG) B.subtype).toLinearMap.coprod
      (LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype).toLinearMap))
    (r : G →* Rˣ) (hr : ContMDiff (Chart EG) (Chart R) ∞ r)
    (hri : Function.Injective (LieGroups.homLieDifferential (I := Chart EG) (J := Chart R) r))
    (p : P →* L) (hp : ContMDiff (Chart EP) (Chart EL) ∞ p)
    (k : M →* L) (i : ↥(P ⊓ K) →* M) (hi : ContMDiff (Chart EC) (Chart EM) ∞ i)
    (hcomm : p.comp (inclusionP P K) = k.comp i)
    (ρ : Representation ℂ M V) (σ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (h : IsHarishChandraModule (IG := Chart EL) (IK := Chart EM) k ρ σ) :
    let ρC := ρ.comp i
    let δ := normalizedParabolicInducingLieAction p hp halfModularCharacter
      (contMDiff_halfModularCharacter (I := Chart EP)) σ
    let S := smoothLocallyFinitePart (Chart EK) (coind (inclusionK P K) ρC)
    let W := S.toSubmodule
    let _ : AddCommGroup W := Submodule.addCommGroup (R := ℂ) (M := coindV (inclusionK P K) ρC) W
    let π := S.toRepresentation
    ∃ A : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ W,
      (∀ u X (f : W), π u (A X f) =
        A (complexifiedGroupAdjoint (I := Chart EG) K.subtype u X) (π u f)) ∧
      (∀ Z : 𝔨, A (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype Z) =
        smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart (I := Chart EK)
          (coind (inclusionK P K) ρC)) Z) ∧
      (∀ Y : 𝔭, ∀ f : W,
        (A (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Chart EP) (J := Chart EG) P.subtype Y) f).val.val 1 =
          δ (1 ⊗ₜ[ℝ] Y) (f.val.val 1)) := by
  intro ρC δ S W _ π
  have hj : ContMDiff (Chart EC) (Chart EP) ∞ (inclusionP P K) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom (inclusionP P K)
      (continuous_subtype_val.subtype_mk _)
  have hχC : halfModularCharacter.comp (inclusionP P K) = 1 :=
    MonoidHom.ext (halfModularCharacter_eq_one_of_compact (inclusionP P K) hj.continuous)
  obtain ⟨hδC, hδCov⟩ := normalizedParabolicInducingLieAction_compact_compatibility
    p hp k i hi (inclusionP P K) hj hcomm halfModularCharacter
    (contMDiff_halfModularCharacter (I := Chart EP)) hχC ρ σ h
  exact exists_originalParabolicCompactLieAction B P K hBP hP hK hC hBK r hr hri
    ρC (h.isSmoothLocallyFinite.comp i hi) δ hδC hδCov

end Langlands.RealCoveringGroups

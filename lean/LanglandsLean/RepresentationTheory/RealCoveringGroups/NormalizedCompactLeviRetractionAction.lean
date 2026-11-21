import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedParabolicCompactLieAction

/-!
# The normalized compact action for the actual Levi intersection

Home entry: §8, the normalized inducing action from a Levi subgroup.
-/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance leviRetractionModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance leviRetractionScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local instance leviRetractionRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation "Chart" F:arg => 𝓘(ℝ, F)

variable {G EG EB EP EK EC EL EM V R : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP] [FiniteDimensional ℝ EP]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [CompleteSpace EL] [FiniteDimensional ℝ EL]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM] [FiniteDimensional ℝ EM]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [AddCommGroup V] [Module ℂ V]
  (B P K L : Subgroup G)
  [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
  [ChartedSpace EP P] [LieGroup (Chart EP) ∞ P] [LocallyCompactSpace P] [SecondCountableTopology P]
  [ChartedSpace EK K] [LieGroup (Chart EK) ∞ K]
  [ChartedSpace EC ↥(P ⊓ K)] [LieGroup (Chart EC) ∞ ↥(P ⊓ K)] [CompactSpace ↥(P ⊓ K)]
  [ChartedSpace EL L] [LieGroup (Chart EL) ∞ L]
  [ChartedSpace EM ↥(L ⊓ K)] [LieGroup (Chart EM) ∞ ↥(L ⊓ K)] [CompactSpace ↥(L ⊓ K)]

local notation "𝔤" => GroupLieAlgebra (Chart EG) G
local notation "𝔭" => GroupLieAlgebra (Chart EP) P
local notation "𝔨" => GroupLieAlgebra (Chart EK) K
local notation "𝔩" => GroupLieAlgebra (Chart EL) L

private abbrev inclusionP := Subgroup.inclusion (show P ⊓ K ≤ P from inf_le_left)
private abbrev inclusionK := Subgroup.inclusion (show P ⊓ K ≤ K from inf_le_right)
private abbrev inclusionL := Subgroup.inclusion (show L ⊓ K ≤ L from inf_le_left)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- If the compact intersection lies in the Levi subgroup, the smooth
compatibility square follows from the Levi retraction identity. The
normalized Lie action thus exists on the compact realization using
the actual compact subgroup of the Levi.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem exists_normalizedCompactLieAction_of_leviRetraction
    (hBP : B ≤ P)
    (hP : ContMDiff (Chart EP) (Chart EG) ∞ P.subtype)
    (hK : ContMDiff (Chart EK) (Chart EG) ∞ K.subtype)
    (hC : ContMDiff (Chart EC) (Chart EG) ∞ (P ⊓ K).subtype)
    (hBK : Function.Surjective ((LieGroups.homLieDifferential (I := Chart EB) (J := Chart EG) B.subtype).toLinearMap.coprod
      (LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype).toLinearMap))
    (f : G →* Rˣ) (hf : ContMDiff (Chart EG) (Chart R) ∞ f)
    (hfi : Function.Injective (LieGroups.homLieDifferential (I := Chart EG) (J := Chart R) f))
    (hLP : L ≤ P) (hCL : P ⊓ K ≤ L)
    (p : P →* L) (hp : Continuous p)
    (hret : ∀ l : L, p (Subgroup.inclusion hLP l) = l)
    (ρ : Representation ℂ ↥(L ⊓ K) V) (σ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (h : IsHarishChandraModule (IG := Chart EL) (IK := Chart EM) (inclusionL K L) ρ σ) :
    let i := Subgroup.inclusion (le_inf hCL (show P ⊓ K ≤ K from inf_le_right))
    let ρC := ρ.comp i
    let hp' : ContMDiff (Chart EP) (Chart EL) ∞ p :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom p hp
    let δ := normalizedParabolicInducingLieAction p hp' halfModularCharacter
      (contMDiff_halfModularCharacter (I := Chart EP)) σ
    let S := smoothLocallyFinitePart (Chart EK) (coind (inclusionK P K) ρC)
    let W := S.toSubmodule
    let _ : AddCommGroup W := Submodule.addCommGroup (R := ℂ) (M := coindV (inclusionK P K) ρC) W
    let π := S.toRepresentation
    ∃ A : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ W,
      (∀ u X (w : W), π u (A X w) =
        A (complexifiedGroupAdjoint (I := Chart EG) K.subtype u X) (π u w)) ∧
      (∀ Z : 𝔨, A (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype Z) =
        smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart (I := Chart EK)
          (coind (inclusionK P K) ρC)) Z) ∧
      (∀ Y : 𝔭, ∀ w : W,
        (A (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Chart EP) (J := Chart EG) P.subtype Y) w).val.val 1 =
          δ (1 ⊗ₜ[ℝ] Y) (w.val.val 1)) := by
  intro i ρC hp' δ S W _ π
  have hi : ContMDiff (Chart EC) (Chart EM) ∞ i :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom i (continuous_subtype_val.subtype_mk _)
  have hcomm : p.comp (inclusionP P K) = (inclusionL K L).comp i := by
    apply MonoidHom.ext
    intro x
    exact hret ((inclusionL K L) (i x))
  exact exists_originalNormalizedParabolicCompactLieAction B P K
    hBP hP hK hC hBK f hf hfi p hp' (inclusionL K L) i hi hcomm ρ σ h

end Langlands.RealCoveringGroups

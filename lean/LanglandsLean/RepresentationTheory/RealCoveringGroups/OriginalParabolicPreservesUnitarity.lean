import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedParabolicCompactLieAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactPreservesUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactHaarMeasure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalParabolicCompactLieAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedParabolicCompactCompatibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HalfModularCharacter

/-!
# Unitarizability of the original normalized compact action

Home entry: `unitary_shimura.compact_induction_haar_pairing`.
-/

noncomputable section

open Representation MeasureTheory
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance unitaryNormalizedOriginalModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance unitaryNormalizedOriginalScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local instance unitaryNormalizedOriginalRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation "Chart" F:arg => 𝓘(ℝ, F)

local instance unitaryNormalizedOriginalTangentFiniteDimensional {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra (Chart E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

variable {G EG EB EP EK EC L EL M EM V R : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [CompleteSpace EG]
  [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP] [FiniteDimensional ℝ EP]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK] [CompleteSpace EK]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [AddCommGroup V] [Module ℂ V]
  (B P K : Subgroup G)
  [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
  [ChartedSpace EP P] [LieGroup (Chart EP) ∞ P] [LocallyCompactSpace P] [SecondCountableTopology P]
  [ChartedSpace EK K] [LieGroup (Chart EK) ∞ K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [MeasurableMul K] [SecondCountableTopology K]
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
set_option maxHeartbeats 2400000 in
/-- The actual normalized compactly realized Lie action is unitarizable
when the Levi coefficient is unitarizable and the ambient Cartan and
parabolic normalization hypotheses hold.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_unitarizable_originalNormalizedParabolicCompactLieAction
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
    (h : IsHarishChandraModule (IG := Chart EL) (IK := Chart EM) k ρ σ)
    (hUnit : IsUnitarizable ρ (realLieAction σ))
    [LieAlgebra.IsKilling ℝ 𝔤]
    (θ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (hθ : IsCartanInvolution θ)
    (hfix : ∀ Z : 𝔨, θ (LieGroups.homLieDifferential (I := Chart EK)
      (J := Chart EG) K.subtype Z) =
      LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype Z)
    (htrace : ∀ Y : 𝔭,
      2 * (scalarCharacterLieDifferential (halfModularCharacter : P →* ℂˣ)
        (contMDiff_halfModularCharacter (I := Chart EP)) Y).re =
        LinearMap.trace ℝ 𝔭 (LieAlgebra.ad ℝ 𝔭 Y)) :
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
          δ (1 ⊗ₜ[ℝ] Y) (f.val.val 1)) ∧
      IsUnitarizable π (realLieAction A) := by
  intro ρC δ S W _ π
  obtain ⟨A, hCov, hActK, hActP⟩ := exists_originalNormalizedParabolicCompactLieAction
    B P K hBP hP hK hC hBK r hr hri p hp k i hi hcomm ρ σ h
  refine ⟨A, hCov, hActK, hActP, ?_⟩
  obtain ⟨c, _, hσ⟩ := hUnit
  let : InnerProductSpace.Core ℂ V := c
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  let : Finite P.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  let : Finite K.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  let da := LieGroups.homLieHom (I := Chart EP) (J := Chart EG) P.subtype hP
  let du := LieGroups.homLieHom (I := Chart EK) (J := Chart EG) K.subtype hK
  have hai : Function.Injective da := injective_mfderiv_of_finite_ker P.subtype hP
  have hui : Function.Injective du := injective_mfderiv_of_finite_ker K.subtype hK
  have hspan : da.toLinearMap.range ⊔ du.toLinearMap.range = ⊤ := by
    rw [← LinearMap.range_coprod, LinearMap.range_eq_top]
    exact surjective_parabolicCompactTangentSum_of_le P K B hBP hP hBK
  let μ : Measure K := Measure.haar
  let : μ.IsMulRightInvariant := isMulRightInvariant_haar_of_compact
  exact isUnitarizable_normalizedParabolicCompact_of_cartanInvolution
    P.subtype hP K.subtype hK (inclusionK P K) ρC p hp σ θ hθ hai hui hfix hspan htrace
    μ r hr hri hσ A hCov hActK hActP

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The normalized compact action constructed from the actual subgroup
inclusions preserves the Haar integral of an invariant Levi Hermitian form.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_invariantHaarHermitianForm_originalNormalizedParabolicCompactLieAction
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
    (h : IsHarishChandraModule (IG := Chart EL) (IK := Chart EM) k ρ σ)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : IsInvariantHermitianForm ρ (realLieAction σ) b)
    [LieAlgebra.IsKilling ℝ 𝔤]
    (θ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (hθ : IsCartanInvolution θ)
    (hfix : ∀ Z : 𝔨, θ (LieGroups.homLieDifferential (I := Chart EK)
      (J := Chart EG) K.subtype Z) =
      LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype Z)
    (htrace : ∀ Y : 𝔭,
      2 * (scalarCharacterLieDifferential (halfModularCharacter : P →* ℂˣ)
        (contMDiff_halfModularCharacter (I := Chart EP)) Y).re =
        LinearMap.trace ℝ 𝔭 (LieAlgebra.ad ℝ 𝔭 Y)) :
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
          δ (1 ⊗ₜ[ℝ] Y) (f.val.val 1)) ∧
      ∃ H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ,
        (∀ v w, H v w = ∫ k, b (v.val.val k) (w.val.val k) ∂(Measure.haar : Measure K)) ∧
        IsInvariantHermitianForm π (realLieAction A) H := by
  intro ρC δ S W _ π
  obtain ⟨A, hCov, hActK, hActP⟩ := exists_originalNormalizedParabolicCompactLieAction
    B P K hBP hP hK hC hBK r hr hri p hp k i hi hcomm ρ σ h
  refine ⟨A, hCov, hActK, hActP, ?_⟩
  let : Finite P.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  let : Finite K.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  let da := LieGroups.homLieHom (I := Chart EP) (J := Chart EG) P.subtype hP
  let du := LieGroups.homLieHom (I := Chart EK) (J := Chart EG) K.subtype hK
  have hai : Function.Injective da := injective_mfderiv_of_finite_ker P.subtype hP
  have hui : Function.Injective du := injective_mfderiv_of_finite_ker K.subtype hK
  have hspan : da.toLinearMap.range ⊔ du.toLinearMap.range = ⊤ := by
    rw [← LinearMap.range_coprod, LinearMap.range_eq_top]
    exact surjective_parabolicCompactTangentSum_of_le P K B hBP hP hBK
  let μ : Measure K := Measure.haar
  let : μ.IsMulRightInvariant := isMulRightInvariant_haar_of_compact
  have hσ (Y : 𝔩) (v w : V) :
      b (σ (1 ⊗ₜ[ℝ] Y) v) w + b v (σ (1 ⊗ₜ[ℝ] Y) w) = 0 :=
    hb.2.2 Y v w
  exact exists_invariantHaarHermitianForm_normalizedParabolicCompact_of_cartanInvolution
    P.subtype hP K.subtype hK (inclusionK P K) ρC p hp σ θ hθ hai hui hfix hspan htrace
    μ r hr hri b hb.1 hσ A hCov hActK hActP

end Langlands.RealCoveringGroups

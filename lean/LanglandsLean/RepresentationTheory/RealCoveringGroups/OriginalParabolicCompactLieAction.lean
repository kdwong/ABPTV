import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactTangentGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactLieAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactEvaluationCovariance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedGroupAdjointDifferential

/-!
# The Lie algebra action for an actual parabolic and compact subgroup

Home entry: `unitary_shimura.parabolic_compact_differential`.
-/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance originalParabolicModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance originalParabolicScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local instance originalParabolicRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

private theorem surjective_baseChange_coprod {P K A : Type*}
    [AddCommGroup P] [Module ℝ P] [AddCommGroup K] [Module ℝ K] [AddCommGroup A] [Module ℝ A]
    (a : P →ₗ[ℝ] A) (b : K →ₗ[ℝ] A) (h : Function.Surjective (a.coprod b)) :
    Function.Surjective ((a.baseChange ℂ).coprod (b.baseChange ℂ)) := by
  let m := (a.baseChange ℂ).coprod (b.baseChange ℂ)
  intro X
  change ∃ Y, m Y = X
  induction X using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero m⟩
  | tmul z X =>
    obtain ⟨⟨Y, Z⟩, hYZ⟩ := h X
    change a Y + b Z = X at hYZ
    refine ⟨⟨z ⊗ₜ[ℝ] Y, z ⊗ₜ[ℝ] Z⟩, ?_⟩
    change a.baseChange ℂ (z ⊗ₜ[ℝ] Y) + b.baseChange ℂ (z ⊗ₜ[ℝ] Z) = z ⊗ₜ[ℝ] X
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, ← TensorProduct.tmul_add, hYZ]
  | add X Y hX hY =>
    obtain ⟨x, rfl⟩ := hX
    obtain ⟨y, rfl⟩ := hY
    exact ⟨x + y, map_add m x y⟩

variable {G EG EB EP EK EC V R : Type*}
  [Group G] [TopologicalSpace G] [T2Space G]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [AddCommGroup V] [Module ℂ V]
  (B P K : Subgroup G)
  [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
  [ChartedSpace EP P] [LieGroup 𝓘(ℝ, EP) ∞ P]
  [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
  [ChartedSpace EC ↥(P ⊓ K)] [LieGroup 𝓘(ℝ, EC) ∞ ↥(P ⊓ K)]

local notation "Chart" F:arg => 𝓘(ℝ, F)
local notation "𝔤" => GroupLieAlgebra (Chart EG) G
local notation "𝔭" => GroupLieAlgebra (Chart EP) P
local notation "𝔨" => GroupLieAlgebra (Chart EK) K

private abbrev inclusionP := Subgroup.inclusion (show P ⊓ K ≤ P from inf_le_left)
private abbrev inclusionK := Subgroup.inclusion (show P ⊓ K ≤ K from inf_le_right)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- For actual subgroup inclusions, a compatible normalized inducing
Lie action gives the ambient Lie action on the smooth compact-finite
part of the original compact realization. The minimal inducing tangent
sum suffices for its construction.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem exists_originalParabolicCompactLieAction
    (hBP : B ≤ P)
    (hP : ContMDiff (Chart EP) (Chart EG) ∞ P.subtype)
    (hK : ContMDiff (Chart EK) (Chart EG) ∞ K.subtype)
    (hC : ContMDiff (Chart EC) (Chart EG) ∞ (P ⊓ K).subtype)
    (hBK : Function.Surjective ((LieGroups.homLieDifferential (I := Chart EB) (J := Chart EG) B.subtype).toLinearMap.coprod
      (LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype).toLinearMap))
    (r : G →* Rˣ) (hr : ContMDiff (Chart EG) (Chart R) ∞ r)
    (hri : Function.Injective (LieGroups.homLieDifferential (I := Chart EG) (J := Chart R) r))
    (ρ : Representation ℂ ↥(P ⊓ K) V) (hρ : IsSmoothLocallyFinite (I := Chart EC) ρ)
    (δ : (ℂ ⊗[ℝ] 𝔭) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hδC : ∀ X : GroupLieAlgebra (Chart EC) ↥(P ⊓ K),
      δ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Chart EC) (J := Chart EP) (inclusionP P K) X) =
        smoothLocallyFiniteDifferential hρ X)
    (hδCov : ∀ c Y v, δ (1 ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := Chart EP) (inclusionP P K c) Y)
        (ρ c v) = ρ c (δ (1 ⊗ₜ[ℝ] Y) v)) :
    let i := inclusionK P K
    let S := smoothLocallyFinitePart (Chart EK) (coind i ρ)
    let W := S.toSubmodule
    let _ : AddCommGroup W := Submodule.addCommGroup (R := ℂ) (M := coindV i ρ) W
    let π := S.toRepresentation
    ∃ L : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ W,
      (∀ k X (f : W), π k (L X f) =
        L (complexifiedGroupAdjoint (I := Chart EG) K.subtype k X) (π k f)) ∧
      (∀ Z : 𝔨, L (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype Z) =
        smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart (I := Chart EK)
          (coind i ρ)) Z) ∧
      (∀ Y : 𝔭, ∀ f : W,
        (L (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Chart EP) (J := Chart EG) P.subtype Y) f).val.val 1 =
          δ (1 ⊗ₜ[ℝ] Y) (f.val.val 1)) := by
  intro i S W _ π
  let j := inclusionP P K
  have hi : ContMDiff (Chart EC) (Chart EK) ∞ i :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom i (continuous_subtype_val.subtype_mk _)
  let dp := (LieGroups.homLieDifferential (I := Chart EP) (J := Chart EG) P.subtype).toLinearMap
  let dk := (LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype).toLinearMap
  let dj := (LieGroups.homLieDifferential (I := Chart EC) (J := Chart EP) j).toLinearMap
  let δ₀ := (δ.toLinearMap.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ 𝔭 1)
  have hSpan : Function.Surjective (dp.coprod dk) :=
    surjective_parabolicCompactTangentSum_of_le P K B hBP hP hBK
  obtain ⟨D, ⟨hDP, hDK⟩, _⟩ := existsUnique_parabolicCompactDifferentialAtIdentity i ρ hi hρ
    dp dk dj δ₀ hSpan (exists_tangent_inf_of_eq_ambient P K hP hK hC) hδC
  let Dℂ := D.liftBaseChange ℂ
  have hP₀ (Y : 𝔭) (f : W) : D (dp Y) f = δ₀ Y (f.val.val 1) :=
    DFunLike.congr_fun (hDP Y) f
  have hK₀ (Z : 𝔨) (f : W) : D (dk Z) f =
      (smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart (I := Chart EK)
        (coind i ρ)) Z f).val.val 1 := DFunLike.congr_fun (hDK Z) f
  let α := complexifiedGroupAdjoint (I := Chart EG) K.subtype
  have hD₀ := parabolicCompactEvaluation_covariant i ρ j P.subtype K.subtype hP hK rfl δ₀ hδCov
    D hSpan hP₀ hK₀
  have hD := parabolicCompactEvaluation_liftBaseChange_covariant i ρ K.subtype D hD₀
  obtain ⟨hA, hα⟩ := isSmoothFiniteRepresentation_complexifiedGroupAdjoint K.subtype hK
  let a : (ℂ ⊗[ℝ] 𝔭) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] 𝔤) :=
    { dp.baseChange ℂ with
      map_lie' := fun {X Y} ↦
        (LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ) (LieGroups.homLieHom P.subtype hP)).map_lie X Y }
  let b := dk.baseChange ℂ
  have hSpanℂ : Function.Surjective (a.toLinearMap.coprod b) := surjective_baseChange_coprod dp dk hSpan
  have hPℂ (Y : ℂ ⊗[ℝ] 𝔭) (f : W) : Dℂ (a Y) f = δ Y (f.val.val 1) := by
    induction Y using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add Y Y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | tmul c Y =>
      change D.liftBaseChange ℂ (c ⊗ₜ[ℝ] dp Y) f = δ (c ⊗ₜ[ℝ] Y) (f.val.val 1)
      rw [LinearMap.liftBaseChange_tmul, LinearMap.smul_apply, hP₀]
      have he : c ⊗ₜ[ℝ] Y = c • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [he, map_smul, LinearMap.smul_apply]
      rfl
  have hKℂ (Z : 𝔨) (f : W) : Dℂ (b (1 ⊗ₜ[ℝ] Z)) f =
      (smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart (I := Chart EK)
        (coind i ρ)) Z f).val.val 1 := by
    change D.liftBaseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] dk Z) f = _
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    exact hK₀ Z f
  have hb := complexifiedGroupAdjoint_compact_tangent K.subtype hK
  have ha := finiteRepresentationDifferential_complexifiedGroupAdjoint r hr hri K.subtype hK hA hα
  obtain ⟨L, hL⟩ := exists_parabolicCompactLieAction_of_evaluation i ρ α Dℂ hA hα hD
    (complexifiedGroupAdjoint_map_lie K.subtype) a b δ hSpanℂ hPℂ hb hKℂ ha
  let T := parabolicCompactActionOfEvaluation i ρ α Dℂ hA hα hD
  have hLT (X : ℂ ⊗[ℝ] 𝔤) : L.toLinearMap X = T X := DFunLike.congr_fun hL X
  refine ⟨L, ?_, ?_, ?_⟩
  · intro k X f
    change π k (L.toLinearMap X f) = L.toLinearMap (α k X) (π k f)
    rw [hLT, hLT]
    exact parabolicCompactActionOfEvaluation_covariant i ρ α Dℂ hA hα hD k X f
  · intro Z
    change L.toLinearMap (b (1 ⊗ₜ[ℝ] Z)) = _
    rw [hLT]
    let b₀ := (TensorProduct.mk ℝ ℂ 𝔤 1).comp dk
    exact parabolicCompactActionOfEvaluation_compact i ρ α Dℂ hA hα hD b₀ hb hKℂ Z
  · intro Y f
    change (L.toLinearMap (a (1 ⊗ₜ[ℝ] Y)) f).val.val 1 = _
    rw [hLT, parabolicCompactActionOfEvaluation_apply, map_one, map_one,
      Module.End.one_apply, Module.End.one_apply]
    exact hPℂ (1 ⊗ₜ[ℝ] Y) f

end Langlands.RealCoveringGroups

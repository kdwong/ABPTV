import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedParabolicInducingAction

/-!
# Naturality of differentiation in the compact realization

Home entry: §8, differentiation in the compact realization.
-/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance compactNaturalityModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance compactNaturalityScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

section CompactActions

variable {C D K EK HK A B V W : Type*}
  [Group C] [Group D] [Group K] [TopologicalSpace K]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK K]
  [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (i : C →* K) (j : D →* K) {ρ : Representation ℂ C V} {τ : Representation ℂ D W}

local notation "Sρ" => smoothLocallyFinitePart IK (coind i ρ)
local notation "Sτ" => smoothLocallyFinitePart IK (coind j τ)
local notation "𝔨" => GroupLieAlgebra IK K
local notation "Aℂ" => (ℂ ⊗[ℝ] A)
local notation "Bℂ" => (ℂ ⊗[ℝ] B)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- A compact intertwiner compatible with the inducing evaluations at
the identity intertwines the differentiated actions on the two compact
realizations. The inducing evaluations are compared on the parabolic
tangent directions.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem parabolicCompactInduction_intertwines_of_evaluation
    (α : Representation ℂ K Aℂ)
    (a : B →ₗ[ℝ] A) (b : 𝔨 →ₗ[ℝ] A)
    (hs : Function.Surjective (a.coprod b))
    (dρ : Bℂ →ₗ[ℂ] Module.End ℂ V) (dτ : Bℂ →ₗ[ℂ] Module.End ℂ W)
    (Tρ : Aℂ →ₗ[ℂ] Module.End ℂ (Sρ).toSubmodule)
    (Tτ : Aℂ →ₗ[ℂ] Module.End ℂ (Sτ).toSubmodule)
    (hρCov : ∀ k X v, (Sρ).toRepresentation k (Tρ X v) =
      Tρ (α k X) ((Sρ).toRepresentation k v))
    (hτCov : ∀ k X w, (Sτ).toRepresentation k (Tτ X w) =
      Tτ (α k X) ((Sτ).toRepresentation k w))
    (hρK : ∀ Z, Tρ (1 ⊗ₜ[ℝ] b Z) =
      smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK)
        (coind i ρ)) Z)
    (hτK : ∀ Z, Tτ (1 ⊗ₜ[ℝ] b Z) =
      smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK)
        (coind j τ)) Z)
    (hρP : ∀ Y v, (Tρ (1 ⊗ₜ[ℝ] a Y) v).val.val 1 = dρ (1 ⊗ₜ[ℝ] Y) (v.val.val 1))
    (hτP : ∀ Y w, (Tτ (1 ⊗ₜ[ℝ] a Y) w).val.val 1 = dτ (1 ⊗ₜ[ℝ] Y) (w.val.val 1))
    (Q : (Sρ).toRepresentation.IntertwiningMap (Sτ).toRepresentation)
    (q : V →ₗ[ℂ] W) (hQ : ∀ v, (Q v).val.val 1 = q (v.val.val 1))
    (hq : ∀ Y v, q (dρ (1 ⊗ₜ[ℝ] Y) v) = dτ (1 ⊗ₜ[ℝ] Y) (q v)) :
    ∀ X v, Q (Tρ X v) = Tτ X (Q v) := by
  have hQK (k : K) (v : (Sρ).toSubmodule) :
      Q ((Sρ).toRepresentation k v) = (Sτ).toRepresentation k (Q v) :=
    Q.isIntertwining _ _ k v
  have hK (Z : 𝔨) (v : (Sρ).toSubmodule) :
      Q (Tρ (1 ⊗ₜ[ℝ] b Z) v) = Tτ (1 ⊗ₜ[ℝ] b Z) (Q v) := by
    rw [hρK, hτK]
    exact smoothLocallyFiniteDifferential_natural
      (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind i ρ))
      (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind j τ)) Q Z v
  have hEval (X : Aℂ) (v : (Sρ).toSubmodule) :
      q ((Tρ X v).val.val 1) = (Tτ X (Q v)).val.val 1 := by
    let evρ : (Sρ).toSubmodule →ₗ[ℂ] V :=
      (compactCoinducedEvaluation (IK := IK) i ρ).toLinearMap
    let evτ : (Sτ).toSubmodule →ₗ[ℂ] W :=
      (compactCoinducedEvaluation (IK := IK) j τ).toLinearMap
    change q (evρ (Tρ X v)) = evτ (Tτ X (Q v))
    have ha (Y : B) : q (evρ (Tρ (1 ⊗ₜ[ℝ] a Y) v)) =
        evτ (Tτ (1 ⊗ₜ[ℝ] a Y) (Q v)) := by
      change q ((Tρ (1 ⊗ₜ[ℝ] a Y) v).val.val 1) = (Tτ (1 ⊗ₜ[ℝ] a Y) (Q v)).val.val 1
      rw [hρP, hτP, hQ, hq]
    have hb (Z : 𝔨) : q (evρ (Tρ (1 ⊗ₜ[ℝ] b Z) v)) =
        evτ (Tτ (1 ⊗ₜ[ℝ] b Z) (Q v)) := by
      change q ((Tρ (1 ⊗ₜ[ℝ] b Z) v).val.val 1) = (Tτ (1 ⊗ₜ[ℝ] b Z) (Q v)).val.val 1
      rw [← hK Z v, hQ]
    induction X using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
    | tmul z X =>
      obtain ⟨⟨Y, Z⟩, rfl⟩ := hs X
      change q (evρ (Tρ (z ⊗ₜ[ℝ] (a Y + b Z)) v)) =
        evτ (Tτ (z ⊗ₜ[ℝ] (a Y + b Z)) (Q v))
      have hscale (U : A) : z ⊗ₜ[ℝ] U = z • ((1 : ℂ) ⊗ₜ[ℝ] U) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [TensorProduct.tmul_add, hscale (a Y), hscale (b Z)]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, ha, hb]
  have hW (k : K) (w : (Sτ).toSubmodule) : ((Sτ).toRepresentation k w).val.val 1 = w.val.val k := by
    change w.val.val (1 * k) = w.val.val k
    rw [one_mul]
  intro X v
  apply Subtype.ext
  apply Subtype.ext
  funext k
  rw [← hW k (Q (Tρ X v)), ← hQK, hQ, hρCov, hEval, hQK, ← hτCov, hW]

end CompactActions

section NormalizedInducingIntertwiners

attribute [local instance] LieRing.ofAssociativeRing

local instance compactNaturalityRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {P EP HP L EL HL U V : Type*}
  [Group P] [TopologicalSpace P] [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [LieGroup IP ∞ P]
  [Group L] [TopologicalSpace L] [NormedAddCommGroup EL] [NormedSpace ℝ EL] [CompleteSpace EL]
  [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL} [ChartedSpace HL L] [LieGroup IL ∞ L]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- A linear map intertwining the Levi Lie actions intertwines the two
normalized inducing differentials on all real parabolic directions.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem normalizedParabolicInducingLieAction_intertwines_real
    (p : P →* L) (hp : ContMDiff IP IL ∞ p)
    (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra IL L) →ₗ⁅ℂ⁆ Module.End ℂ U)
    (τ : (ℂ ⊗[ℝ] GroupLieAlgebra IL L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (F : U →ₗ[ℂ] V) (hF : ∀ X u, F (σ X u) = τ X (F u))
    (Y : GroupLieAlgebra IP P) (u : U) :
    F (normalizedParabolicInducingLieAction p hp χ hχ σ (1 ⊗ₜ[ℝ] Y) u) =
      normalizedParabolicInducingLieAction p hp χ hχ τ (1 ⊗ₜ[ℝ] Y) (F u) := by
  rw [normalizedParabolicInducingLieAction_real_apply, normalizedParabolicInducingLieAction_real_apply,
    map_add, map_smul, hF]

end NormalizedInducingIntertwiners

end Langlands.RealCoveringGroups

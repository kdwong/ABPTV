import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteDifferential
import LieGroups.LinearLieAlgebra

/-!
# Normalized inducing actions for a Levi retraction

Home entry: `unitary_shimura.normalized_parabolic_inducing_action`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance normalizedInducingRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance normalizedInducingModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance normalizedInducingScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {P EP HP : Type*} [Group P] [TopologicalSpace P]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [LieGroup IP ∞ P]

local notation "𝔭" => GroupLieAlgebra IP P

/-- A smooth scalar character differentiates to a complex-valued real Lie
algebra homomorphism in the tangent coordinates of the units group.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
def scalarCharacterLieDifferential (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ) :
    𝔭 →ₗ⁅ℝ⁆ ℂ :=
  (LieGroups.unitsLieAlgebraEquiv (A := ℂ)).toLieHom.comp (LieGroups.homLieHom χ hχ)

set_option backward.isDefEq.respectTransparency false in
/-- The differential of a scalar character is invariant under the actual
adjoint action of the group.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem scalarCharacterLieDifferential_adjoint
    (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ) (g : P) (X : 𝔭) :
    scalarCharacterLieDifferential χ hχ (LieGroups.lieAdjoint (I := IP) g X) =
      scalarCharacterLieDifferential χ hχ X := by
  have hc : (MulAut.conj (χ g)).toMonoidHom = MonoidHom.id ℂˣ := by
    apply MonoidHom.ext
    intro u
    change χ g * u * (χ g)⁻¹ = u
    rw [mul_comm (χ g) u, mul_assoc, mul_inv_cancel, mul_one]
  have h := LieGroups.homLieDifferential_adjoint χ hχ g X
  let dχ := LieGroups.homLieDifferential (I := IP) (J := 𝓘(ℝ, ℂ)) χ
  change dχ (LieGroups.lieAdjoint (I := IP) g X) =
    LieGroups.homLieDifferential (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) (MulAut.conj (χ g)).toMonoidHom
      (dχ X) at h
  rw [hc, LieGroups.homLieDifferential_id, ContinuousLinearMap.id_apply] at h
  exact congrArg (LieGroups.unitsLieAlgebraEquiv (A := ℂ)) h

set_option backward.isDefEq.respectTransparency false in
/-- Triviality of the character on a smooth group homomorphism implies
vanishing of the character differential on its actual tangent image.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem scalarCharacterLieDifferential_eq_zero_of_comp_eq_one
    {C EC HC : Type*} [Group C] [TopologicalSpace C]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
    {IC : ModelWithCorners ℝ EC HC} [ChartedSpace HC C]
    (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ)
    (j : C →* P) (hj : ContMDiff IC IP ∞ j) (h : χ.comp j = 1) (Z : GroupLieAlgebra IC C) :
    scalarCharacterLieDifferential χ hχ (LieGroups.homLieDifferential (I := IC) (J := IP) j Z) = 0 := by
  have hc := LieGroups.homLieDifferential_comp j χ hj hχ
  rw [h] at hc
  have hz : LieGroups.homLieDifferential (I := IC) (J := 𝓘(ℝ, ℂ)) (1 : C →* ℂˣ) Z = 0 := by
    change (mfderiv IC 𝓘(ℝ, ℂ) (fun _ : C ↦ (1 : ℂˣ)) 1) Z = 0
    simp only [mfderiv_const, zero_apply]
  have hd : LieGroups.homLieDifferential (I := IP) (J := 𝓘(ℝ, ℂ)) χ
      (LieGroups.homLieDifferential (I := IC) (J := IP) j Z) = 0 :=
    (DFunLike.congr_fun hc Z).symm.trans hz
  change LieGroups.unitsLieAlgebraEquiv (A := ℂ)
    (LieGroups.homLieDifferential (I := IP) (J := 𝓘(ℝ, ℂ)) χ
      (LieGroups.homLieDifferential (I := IC) (J := IP) j Z)) = 0
  rw [hd, map_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem liftBaseChange_scalarCharacterLieDifferential_lie
    (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ) (X Y : ℂ ⊗[ℝ] 𝔭) :
    (scalarCharacterLieDifferential χ hχ).toLinearMap.liftBaseChange ℂ ⁅X, Y⁆ = 0 := by
  let d := scalarCharacterLieDifferential χ hχ
  let l := d.toLinearMap.liftBaseChange ℂ
  change l ⁅X, Y⁆ = 0
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Z hX hZ => simp only [add_lie, map_add, hX, hZ, add_zero]
  | tmul x X =>
    induction Y using TensorProduct.induction_on with
    | zero => rw [lie_zero (x ⊗ₜ[ℝ] X), map_zero]
    | add Y Z hY hZ => rw [lie_add (x ⊗ₜ[ℝ] X) Y Z, map_add, hY, hZ, add_zero]
    | tmul y Y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul]
      change d.toLinearMap.liftBaseChange ℂ ((x * y) ⊗ₜ[ℝ] ⁅X, Y⁆) = 0
      rw [LinearMap.liftBaseChange_tmul]
      change (x * y) • d ⁅X, Y⁆ = 0
      rw [d.map_lie, Ring.lie_def, mul_comm (d X), sub_self, smul_zero]

section Action

variable {L EL HL V : Type*} [Group L] [TopologicalSpace L]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [CompleteSpace EL] [TopologicalSpace HL]
  {IL : ModelWithCorners ℝ EL HL} [ChartedSpace HL L] [LieGroup IL ∞ L]
  [AddCommGroup V] [Module ℂ V]

local notation "𝔩" => GroupLieAlgebra IL L

set_option backward.isDefEq.respectTransparency false in
/-- Pull back the Levi action through the differential of the retraction
and add the scalar differential of the normalizing character.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
def normalizedParabolicInducingLieAction
    (p : P →* L) (hp : ContMDiff IP IL ∞ p)
    (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ)
    (σ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ V) : (ℂ ⊗[ℝ] 𝔭) →ₗ⁅ℂ⁆ Module.End ℂ V := by
  let dp := LieGroups.homLieHom p hp
  let dpℂ : (ℂ ⊗[ℝ] 𝔭) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] 𝔩) :=
    { dp.toLinearMap.baseChange ℂ with
      map_lie' := fun {X Y} ↦ (LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ) dp).map_lie X Y }
  let T := σ.comp dpℂ
  let s := (scalarCharacterLieDifferential χ hχ).toLinearMap.liftBaseChange ℂ
  let m := (LinearMap.lsmul ℂ (Module.End ℂ V)).flip (1 : Module.End ℂ V)
  refine { T.toLinearMap + m.comp s with map_lie' := ?_ }
  intro X Y
  change T ⁅X, Y⁆ + s ⁅X, Y⁆ • 1 = ⁅T X + s X • 1, T Y + s Y • 1⁆
  have hs : s ⁅X, Y⁆ = 0 := liftBaseChange_scalarCharacterLieDifferential_lie χ hχ X Y
  rw [T.map_lie, hs, zero_smul, add_zero]
  have h₁ (A : Module.End ℂ V) : ⁅A, (1 : Module.End ℂ V)⁆ = 0 := by simp [Ring.lie_def]
  have h₂ (A : Module.End ℂ V) : ⁅(1 : Module.End ℂ V), A⁆ = 0 := by simp [Ring.lie_def]
  simp only [add_lie, lie_add, smul_lie, lie_smul, h₁, h₂, smul_zero, add_zero]

/-- On the real tangent inclusion, the normalized action is the Levi
differential plus scalar multiplication by the character differential.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem normalizedParabolicInducingLieAction_real_apply
    (p : P →* L) (hp : ContMDiff IP IL ∞ p)
    (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ)
    (σ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ V) (X : 𝔭) (v : V) :
    normalizedParabolicInducingLieAction p hp χ hχ σ (1 ⊗ₜ[ℝ] X) v =
      σ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IP) (J := IL) p X) v +
        scalarCharacterLieDifferential χ hχ X • v := by
  change σ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IP) (J := IL) p X) v +
    ((scalarCharacterLieDifferential χ hχ).toLinearMap.liftBaseChange ℂ (1 ⊗ₜ[ℝ] X)) • v = _
  rw [LinearMap.liftBaseChange_tmul, one_smul]
  rfl

end Action

end Langlands.RealCoveringGroups

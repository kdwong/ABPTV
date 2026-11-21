import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedParabolicInducingAction

/-!
# Compatibility of the normalized inducing action on the compact intersection

Home entry: `unitary_shimura.normalized_parabolic_inducing_action`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance normalizedCompactRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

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

variable {P EP HP C EC HC : Type*}
  [Group P] [TopologicalSpace P]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [LieGroup IP ∞ P]
  [Group C] [TopologicalSpace C] [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC} [ChartedSpace HC C] [LieGroup IC ∞ C]

local notation "𝔭" => GroupLieAlgebra IP P

set_option backward.isDefEq.respectTransparency false in
/-- The normalized inducing action of a Levi Harish-Chandra module
agrees with the actual compact differential and is covariant under the
compact intersection when the normalizing character is trivial there.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem normalizedParabolicInducingLieAction_compact_compatibility
    (p : P →* L) (hp : ContMDiff IP IL ∞ p)
    (k : M →* L) (i : C →* M) (hi : ContMDiff IC IM ∞ i)
    (j : C →* P) (hj : ContMDiff IC IP ∞ j) (hcomm : p.comp j = k.comp i)
    (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ) (hχC : χ.comp j = 1)
    (ρ : Representation ℂ M V) (σ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (h : IsHarishChandraModule (IG := IL) (IK := IM) k ρ σ) :
    let ρC := ρ.comp i
    let hρC := h.isSmoothLocallyFinite.comp i hi
    let δ := normalizedParabolicInducingLieAction p hp χ hχ σ
    (∀ Z : GroupLieAlgebra IC C,
      δ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IC) (J := IP) j Z) =
        smoothLocallyFiniteDifferential hρC Z) ∧
    (∀ (c : C) (Y : 𝔭) (v : V),
      δ (1 ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := IP) (j c) Y) (ρC c v) = ρC c (δ (1 ⊗ₜ[ℝ] Y) v)) := by
  intro ρC hρC δ
  let dp := LieGroups.homLieDifferential (I := IP) (J := IL) p
  let dj := LieGroups.homLieDifferential (I := IC) (J := IP) j
  let dk := LieGroups.homLieDifferential (I := IM) (J := IL) k
  let di := LieGroups.homLieDifferential (I := IC) (J := IM) i
  have hDcomm (Z : GroupLieAlgebra IC C) : dp (dj Z) = dk (di Z) := by
    have h₁ := LieGroups.homLieDifferential_comp j p hj hp
    have h₂ := LieGroups.homLieDifferential_comp i k hi h.1
    rw [hcomm] at h₁
    exact DFunLike.congr_fun (h₁.symm.trans h₂) Z
  constructor
  · intro Z
    apply LinearMap.ext
    intro v
    change normalizedParabolicInducingLieAction p hp χ hχ σ (1 ⊗ₜ[ℝ] dj Z) v =
      smoothLocallyFiniteDifferential hρC Z v
    rw [normalizedParabolicInducingLieAction_real_apply,
      scalarCharacterLieDifferential_eq_zero_of_comp_eq_one χ hχ j hj hχC,
      zero_smul, add_zero, hDcomm]
    change σ (1 ⊗ₜ[ℝ] dk (di Z)) v = smoothLocallyFiniteDifferential hρC Z v
    rw [smoothLocallyFiniteDifferential_comp_hom h.isSmoothLocallyFinite i hi,
      h.smoothLocallyFiniteDifferential_eq]
  · intro c Y v
    have hpoint : p (j c) = k (i c) := DFunLike.congr_fun hcomm c
    have hAd : dp (LieGroups.lieAdjoint (I := IP) (j c) Y) =
        LieGroups.lieAdjoint (I := IL) (k (i c)) (dp Y) := by
      have hh := LieGroups.homLieDifferential_adjoint p hp (j c) Y
      rw [hpoint] at hh
      exact hh
    have hcov := h.2.2.2.2.1 (i c) ((1 : ℂ) ⊗ₜ[ℝ] dp Y) v
    simp only [TensorProduct.map_tmul, LinearMap.id_apply] at hcov
    change ρ (i c) (σ (1 ⊗ₜ[ℝ] dp Y) v) =
      σ (1 ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := IL) (k (i c)) (dp Y)) (ρ (i c) v) at hcov
    change normalizedParabolicInducingLieAction p hp χ hχ σ
        (1 ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := IP) (j c) Y) (ρ (i c) v) =
      ρ (i c) (normalizedParabolicInducingLieAction p hp χ hχ σ (1 ⊗ₜ[ℝ] Y) v)
    rw [normalizedParabolicInducingLieAction_real_apply, normalizedParabolicInducingLieAction_real_apply,
      hAd, scalarCharacterLieDifferential_adjoint, map_add, map_smul, hcov]

end Langlands.RealCoveringGroups

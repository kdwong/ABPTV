import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDistinguishedPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedDistinguishedHarishChandra

/-! # Recovery of the inducing type from the distinguished quotient -/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance distinguishedCartanRecoveryRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2700000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The Cartan restriction of a compact type occurring in the
distinguished quotient is equivalent to the inducing Cartan type,
provided the restriction is irreducible.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem nonempty_equiv_inducingType_of_distinguishedJointRepresentation
    {EG EB EK G A W U : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (B K M : Subgroup G) [Finite M] [CompactSpace K] (hM : M = B ⊓ K)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (hret : ∀ x : M, m (Subgroup.inclusion (hM.le.trans inf_le_left) x) = x)
    (hlogM : logA.comp (Subgroup.inclusion (hM.le.trans inf_le_left)) = 1)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (δ : Representation ℂ M W) [Representation.IsIrreducible δ]
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    (μ : Representation ℂ K U)
    [Representation.IsIrreducible (μ.comp (Subgroup.inclusion (hM.le.trans inf_le_right)))]
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) (inferInstance : Module.Finite ℂ U) μ)
    {W₀ : Type*} [AddCommGroup W₀] [Module ℂ W₀] (μ₀ : Representation ℂ K W₀) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ positiveRoots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA δ positiveRoots ν
    ∀ (hJ : HasDistinguishedJointTypeSubquotient (W := P.toSubmodule) μ₀ P.toRepresentation d),
      let J := distinguishedJointRepresentation (V := P.toSubmodule) hJ
      (∃ f : μ.IntertwiningMap J.compactAction, f ≠ 0) →
      Nonempty (Representation.Equiv (μ.comp (Subgroup.inclusion (hM.le.trans inf_le_right))) δ) := by
  intro P instP d hJ J hμJ
  let V : Type _ := P.toSubmodule
  let ρ : Representation ℂ K V := P.toRepresentation
  let R : Subalgebra ℂ (Module.End ℂ V) := jointActionAlgebra ρ d
  let : Module R V := Subalgebra.moduleLeft R
  let : IsScalarTower ℂ R V := ⟨fun _ _ _ ↦ rfl⟩
  let κ : K →* R := jointActionCompactHom ρ d
  let h : HasDistinguishedTypeSubquotient (A := R) (V := V) κ μ₀ := hJ
  let S := h.numerator
  let : AddCommGroup S := @Submodule.addCommGroup R V inferInstance instP (Subalgebra.moduleLeft R) S
  let : Module ℝ S := Module.restrictScalars ℝ ℂ S
  let : IsScalarTower ℝ ℂ S := IsScalarTower.restrictScalars ℝ ℂ S
  let T : Type _ := h.constituent
  let π : Representation ℂ K S := algebraActionRepresentation (A := R) κ S
  let τ : Representation ℂ K T := algebraActionRepresentation (A := R) κ T
  let p : π.IntertwiningMap ρ :=
    ⟨S.subtype.restrictScalars ℂ, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩
  let q : π.IntertwiningMap τ := algebraActionIntertwiner (A := R) κ h.denominator.mkQ
  obtain ⟨f, hf⟩ := hμJ
  exact nonempty_equiv_inducingType_of_normalizedPrincipalSeries_subquotient
    B K M hM m logA hm hlog hret hlogM b k hBK hb hk δ positiveRoots ν μ hμ π τ
    p Subtype.val_injective q h.denominator.mkQ_surjective f hf

end Langlands.RealCoveringGroups

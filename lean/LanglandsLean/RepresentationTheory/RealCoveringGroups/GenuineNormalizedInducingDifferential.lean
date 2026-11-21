import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import LanglandsLean.RepresentationTheory.RealCoveringGroups.VectorCharacterRootDifferential

/-!
# The original normalized inducing differential for arbitrary Cartan type

The discrete Cartan projection is locally constant at the identity.
The original normalized inducing action therefore has differential given
by the original parameter plus the positive-root half-sum, for every
inducing representation. The actual equivariant functions satisfy the
corresponding left differential and identity-evaluation formulas.
Positive-root vanishing is derived from the original Borel differential
image and an infinitesimally faithful linear realization.

Home node: `unitary_shimura.infinitesimal_character`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct Topology

namespace Langlands.RealCoveringGroups

open LieAlgebra LieModule

set_option backward.isDefEq.respectTransparency false in
/-- The actual normalized inducing action has the parameter-plus-half-sum
differential at the identity for any representation of the discrete Cartan. -/
theorem normalizedInducingRepresentation_mfderiv_one
    {EB HB B A M W : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] [Group B] [TopologicalSpace B] [ChartedSpace HB B]
    (IB : ModelWithCorners ℝ EB HB)
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W]
    (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M W)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (hm : Continuous m)
    (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))
    (w : W) (Y : TangentSpace IB (1 : B)) :
    mfderiv IB 𝓘(ℝ, W)
        (fun b : B ↦ normalizedInducingRepresentation m logA δ roots ν b w) 1 Y =
      (ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α))
        (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y) • w := by
  let η := ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α)
  let L₀ : B → A := fun b ↦ (logA b).toAdd
  let L := η.toContinuousLinearMap
  have hzero : L₀ (1 : B) = 0 := by simp [L₀]
  have hη : HasMFDerivAt IB 𝓘(ℝ, ℂ) (fun b : B ↦ η (L₀ b)) 1
      (L.comp (mfderiv IB 𝓘(ℝ, A) L₀ 1)) :=
    L.hasFDerivAt.hasMFDerivAt.comp 1
      (hlog.mdifferentiableAt (x := (1 : B)) (by simp)).hasMFDerivAt
  have he :=
    ((Complex.hasStrictFDerivAt_exp_real (η (L₀ (1 : B)))).hasFDerivAt.hasMFDerivAt).comp 1 hη
  have hexp : HasMFDerivAt IB 𝓘(ℝ, ℂ)
      (fun b : B ↦ Complex.exp (η (L₀ b))) 1
      (L.comp (mfderiv IB 𝓘(ℝ, A) L₀ 1)) := by
    simp only [hzero, map_zero, Complex.exp_zero, one_smul] at he
    change HasMFDerivAt IB 𝓘(ℝ, ℂ)
      (fun b : B ↦ Complex.exp (η (L₀ b))) 1
      ((ContinuousLinearMap.id ℝ ℂ).comp (L.comp (mfderiv IB 𝓘(ℝ, A) L₀ 1))) at he
    rw [ContinuousLinearMap.id_comp] at he
    exact he
  let S : ℂ →L[ℝ] W := (ContinuousLinearMap.id ℝ ℂ).smulRight w
  have hw := S.hasFDerivAt.hasMFDerivAt.comp 1 hexp
  have hval := DFunLike.congr_fun hw.mfderiv Y
  change mfderiv IB 𝓘(ℝ, W) (fun b : B ↦ Complex.exp (η (L₀ b)) • w) 1 Y =
    η (mfderiv IB 𝓘(ℝ, A) L₀ 1 Y) • w at hval
  have hloc : IsLocallyConstant (fun b : B ↦ m b) :=
    (IsLocallyConstant.iff_continuous _).mpr hm
  have hmone : ∀ᶠ b : B in 𝓝 (1 : B), m b = 1 := by
    simpa only [map_one] using hloc.eventually_eq (1 : B)
  have hfun : (fun b : B ↦ normalizedInducingRepresentation m logA δ roots ν b w)
      =ᶠ[𝓝 (1 : B)] (fun b : B ↦ Complex.exp (η (L₀ b)) • w) := by
    filter_upwards [hmone] with b hb
    simp [normalizedInducingRepresentation, hb, η, L₀]
  rw [hfun.mfderiv_eq]
  exact hval

local instance genuineInducingDifferentialRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

section OriginalInducing

variable {E H EB HB G A M W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [Group M] [TopologicalSpace M] [DiscreteTopology M]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
  (B K : Subgroup G) (IB : ModelWithCorners ℝ EB HB)
  [ChartedSpace HB B] [LieGroup IB ∞ B]
  (hB : ContMDiff IB I ∞ (B.subtype : B → G))
  (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M W)
  (hm : Continuous m)
  (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))
  (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)

local notation "P" => normalizedPrincipalSeries I B K m logA δ roots ν
local notation "ρ₀" => (1 / 2 : ℝ) •
  (LinearMap.comp (Algebra.linearMap ℝ ℂ) (∑ α ∈ roots, α))

include hB hm hlog

set_option backward.isDefEq.respectTransparency false in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [LieGroup IB ∞ B] in
/-- Differentiate the actual original left covariance at every group point,
retaining the original inducing representation and normalization. -/
theorem original_normalizedInducing_left_differential_of_discrete_cartan
    (f : (P).toSubmodule) (Y : GroupLieAlgebra IB B) (g : G) :
    mfderiv I 𝓘(ℝ, W) (fun h : G ↦ f.val.val (h * g)) (1 : G)
        (mfderiv IB I B.subtype (1 : B) Y) =
      (ν + ρ₀) (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y) •
        f.val.val g := by
  have hcov : (fun b : B ↦ f.val.val ((b : G) * g)) =
      fun b : B ↦ normalizedInducingRepresentation m logA δ roots ν b (f.val.val g) := by
    funext b
    exact f.val.property b g
  have hleft : ContMDiff I 𝓘(ℝ, W) ∞ (fun h : G ↦ f.val.val (h * g)) :=
    f.property.1.comp contMDiff_mul_right
  have hchain := mfderiv_comp_apply_of_eq (1 : B)
    (hleft.mdifferentiableAt (x := (1 : G)) (by simp))
    (hB.mdifferentiableAt (x := (1 : B)) (by simp))
    (show B.subtype (1 : B) = (1 : G) from map_one B.subtype) Y
  calc
    _ = mfderiv IB 𝓘(ℝ, W) (fun b : B ↦ f.val.val ((b : G) * g)) 1 Y :=
      hchain.symm
    _ = _ := by
      rw [hcov]
      exact normalizedInducingRepresentation_mfderiv_one IB m logA δ roots ν hm hlog
        (f.val.val g) Y

set_option backward.isDefEq.respectTransparency false in
omit [LieGroup IB ∞ B] in
/-- At the identity the actual original principal-series Lie action on an
included Borel tangent has the original parameter-plus-half-sum value. -/
theorem original_normalizedPrincipalSeries_borel_identity_value_of_discrete_cartan
    (f : (P).toSubmodule) (Y : GroupLieAlgebra IB B) :
    (normalizedPrincipalSeriesLieAction I B K m logA δ roots ν
        (1 ⊗ₜ[ℝ] mfderiv IB I B.subtype (1 : B) Y) f).val.val (1 : G) =
      (ν + ρ₀) (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y) •
        f.val.val (1 : G) := by
  let f' : (smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype
      (normalizedInducingRepresentation m logA δ roots ν)).toSubmodule := f
  have heval := differentiatedInducedAction_tmul_apply (I := I) K.subtype B.subtype
    (normalizedInducingRepresentation m logA δ roots ν)
      (1 : ℂ) (mfderiv IB I B.subtype (1 : B) Y) f' (1 : G)
  change (normalizedPrincipalSeriesLieAction I B K m logA δ roots ν
      (1 ⊗ₜ[ℝ] mfderiv IB I B.subtype (1 : B) Y) f).val.val (1 : G) =
      (1 : ℂ) • rightTranslationDerivative I
        (mfderiv IB I B.subtype (1 : B) Y) f.val.val (1 : G) at heval
  rw [one_smul] at heval
  refine heval.trans ?_
  change mfderiv I 𝓘(ℝ, W) (fun t : G ↦ f.val.val ((1 : G) * t)) 1
    (mfderiv IB I B.subtype 1 Y) = _
  have h := original_normalizedInducing_left_differential_of_discrete_cartan
    I B K IB hB m logA δ hm hlog roots ν f Y 1
  have hfun : (fun h : G ↦ f.val.val (h * (1 : G))) =
      (fun t : G ↦ f.val.val ((1 : G) * t)) := by
    funext t
    rw [mul_one, one_mul]
  rw [hfun] at h
  exact h

end OriginalInducing

local instance genuineInducingRootFiniteDimensional
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group G] [TopologicalSpace G] [ChartedSpace H G] :
    FiniteDimensional ℝ (GroupLieAlgebra I G) := by
  change FiniteDimensional ℝ E
  infer_instance

section PositiveRoots

variable {E H EB HB G A M W D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
  [FiniteDimensional ℝ EB] [TopologicalSpace HB]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [Group M] [TopologicalSpace M] [DiscreteTopology M]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
  (B K : Subgroup G) (IB : ModelWithCorners ℝ EB HB)
  [ChartedSpace HB B] [LieGroup IB ∞ B] [BoundarylessManifold IB B]
  (hB : ContMDiff IB I ∞ (B.subtype : B → G))
  (R : G →* Dˣ) (hR : ContMDiff I 𝓘(ℝ, D) ∞ R)
  (hRd : Function.Injective (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, D)) R))
  (a : LieSubalgebra ℝ (GroupLieAlgebra I G))
  [a.IsCartanSubalgebra]
  (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
  (hBimage : (LieGroups.homLieDifferential (I := IB) (J := I)
      B.subtype).toLinearMap.range = a.toSubmodule ⊔
        (⨆ β : {β : a.root // 0 < β.1 H₀},
          (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
  (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M W)
  (hm : Continuous m)
  (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))
  (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)

set_option quotPrecheck false in
local notation "N" => (⨆ β : {β : a.root // 0 < β.1 H₀},
  (rootSpace a (β.1.1 : a → ℝ)).toSubmodule)
local notation "P" => normalizedPrincipalSeries I B K m logA δ roots ν

include hB hR hRd hreg hBimage hm hlog

set_option backward.isDefEq.respectTransparency false in
/-- The original left inducing differential vanishes on the full positive
root sum. Only injectivity of the linear realization differential is required;
the actual inducing representation may be nontrivial. -/
theorem original_normalizedPrincipalSeries_positive_differential_zero_of_discrete_cartan
    (f : (P).toSubmodule) (X : GroupLieAlgebra I G) (hX : X ∈ N) (g : G) :
    mfderiv I 𝓘(ℝ, W) (fun h : G ↦ f.val.val (h * g)) 1 X = 0 := by
  classical
  let j := LieGroups.homLieHom (I := IB) (J := I) B.subtype hB
  let Dlog : GroupLieAlgebra IB B →ₗ[ℝ] A :=
    (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1).toLinearMap
  have hja : j.toLinearMap.range = a.toSubmodule ⊔ N := hBimage
  have hN : N ≤ j.toLinearMap.range := by rw [hja]; exact le_sup_right
  have hHmem : (H₀ : GroupLieAlgebra I G) ∈ j.toLinearMap.range := by
    rw [hja]
    exact (le_sup_left : a.toSubmodule ≤ a.toSubmodule ⊔ N) H₀.property
  obtain ⟨Y₀, hY₀⟩ := hHmem
  change j Y₀ = (H₀ : GroupLieAlgebra I G) at hY₀
  let : Finite B.subtype.ker := by
    rw [B.subtype.ker_eq_bot_iff.mpr Subtype.coe_injective]
    infer_instance
  have hji : Function.Injective (LieGroups.homLieDifferential
      (I := IB) (J := I) B.subtype) := injective_mfderiv_of_finite_ker B.subtype hB
  have hj : Function.Injective j := hji
  let RB := R.comp B.subtype
  have hRB : ContMDiff IB 𝓘(ℝ, D) ∞ RB := hR.comp hB
  have hRBd : Function.Injective (LieGroups.homLieDifferential
      (I := IB) (J := 𝓘(ℝ, D)) RB) := by
    rw [LieGroups.homLieDifferential_comp B.subtype R hB hR]
    exact hRd.comp hji
  have hDlog (Y Z : GroupLieAlgebra IB B) : Dlog ⁅Y, Z⁆ = 0 :=
    vectorCharacter_mfderiv_lie_eq_zero IB RB hRB hRBd logA hlog Y Z
  let l : GroupLieAlgebra I G →L[ℝ] W :=
    mfderiv I 𝓘(ℝ, W) (fun h : G ↦ f.val.val (h * g)) 1
  have hker : N ≤ l.toLinearMap.ker := by
    refine iSup_le fun β ↦ ?_
    intro Z hZ
    have hZN : Z ∈ N :=
      (le_iSup_of_le β le_rfl : (rootSpace a (β.1.1 : a → ℝ)).toSubmodule ≤ N) hZ
    obtain ⟨YB, hYB⟩ := hN hZN
    change j YB = Z at hYB
    have hYroot : j YB ∈ rootSpace a (β.1.1 : a → ℝ) := hYB.symm ▸ hZ
    have hz := linearCharacter_eq_zero_of_ambient_rootSpace Dlog hDlog j hj
      a H₀ Y₀ hY₀ (β.1.1 : a → ℝ) (hreg β.1) YB hYroot
    have hd := original_normalizedInducing_left_differential_of_discrete_cartan
      I B K IB hB m logA δ hm hlog roots ν f YB g
    change l (j YB) =
      (ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ β ∈ roots, β))
        (Dlog YB) • f.val.val g at hd
    rw [hYB, hz, map_zero, zero_smul] at hd
    exact hd
  exact hker hX

set_option backward.isDefEq.respectTransparency false in
/-- Every original positive-root tangent annihilates identity evaluation of
the actual original principal-series Lie action for arbitrary Cartan type. -/
theorem original_normalizedPrincipalSeries_positive_identity_zero_of_discrete_cartan
    (f : (P).toSubmodule) (X : GroupLieAlgebra I G) (hX : X ∈ N) :
    (normalizedPrincipalSeriesLieAction I B K m logA δ roots ν
      (1 ⊗ₜ[ℝ] X) f).val.val (1 : G) = 0 := by
  let f' : (smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype
      (normalizedInducingRepresentation m logA δ roots ν)).toSubmodule := f
  have heval := differentiatedInducedAction_tmul_apply (I := I) K.subtype B.subtype
    (normalizedInducingRepresentation m logA δ roots ν) (1 : ℂ) X f' (1 : G)
  change (normalizedPrincipalSeriesLieAction I B K m logA δ roots ν
      (1 ⊗ₜ[ℝ] X) f).val.val (1 : G) =
      (1 : ℂ) • rightTranslationDerivative I X f.val.val (1 : G) at heval
  rw [one_smul] at heval
  apply heval.trans
  change mfderiv I 𝓘(ℝ, W) (fun t : G ↦ f.val.val (1 * t)) 1 X = 0
  have hfun : (fun t : G ↦ f.val.val (1 * t)) =
      (fun t : G ↦ f.val.val (t * 1)) := by
    funext t
    rw [one_mul, mul_one]
  rw [hfun]
  exact original_normalizedPrincipalSeries_positive_differential_zero_of_discrete_cartan
    I B K IB hB R hR hRd a H₀ hreg hBimage m logA δ hm hlog roots ν f X hX 1

end PositiveRoots


end Langlands.RealCoveringGroups

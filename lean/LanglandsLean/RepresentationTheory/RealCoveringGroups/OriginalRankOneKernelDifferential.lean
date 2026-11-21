import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneAdjointRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelUpperRootLogarithm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedInducingDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GenuineNormalizedInducingDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRootRotationDifferentiation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneEvenSineKernels
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeARealRankOneSineMoments
import Mathlib.Tactic

/-!
# Original Cartan and upper-root kernel differential identities

Apply the actual original rank-one adjoint formulas to the actual
original normalized inducing differential. The original upper-root
logarithm vanishes by theorem, and the actual compact generator is the
derivative of the original scalar orbit function. The exact scalar kernel
integrals then give the original principal-series identities.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra MeasureTheory
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance originalKernelDifferentialRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- Scalar covariance identities give the original Cartan and upper-root
integral identities along the selected rotation. -/
theorem original_principalSeries_rankOneKernel_cartan_and_upper_of_covariance
    {E H EB HB EK HK G A M D : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G]
    [BoundarylessManifold I G]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [FiniteDimensional ℝ EB] [TopologicalSpace HB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (B K : Subgroup G) (IB : ModelWithCorners ℝ EB HB) (IK : ModelWithCorners ℝ EK HK)
    [ChartedSpace HB B] [LieGroup IB ∞ B] [BoundarylessManifold IB B]
    [ChartedSpace HK K] [LieGroup IK ∞ K]
    (hB : ContMDiff IB I ∞ (B.subtype : B → G))
    (hK : ContMDiff IK I ∞ (K.subtype : K → G))
    (R : G →* Dˣ) (hR : ContMDiff I 𝓘(ℝ, D) ∞ R) (hRi : Function.Injective R)
    (m : B →* M) (logA : B →* Multiplicative A)
    (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (r : ℝ → K) (hr : IsNormalizedRootRotation (IG := I) (IK := IK) K.subtype φ r)
    (Φ : RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ 1 X = φ (sl2TangentLieEquiv X))
    (YH YE : GroupLieAlgebra IB B)
    (hYH : mfderiv IB I B.subtype 1 YH = φ sl2H)
    (hYE : mfderiv IB I B.subtype 1 YE = φ sl2E)
    (s : ℂ) (w : ℝ → ℂ)
    (hCartan : ∀ (F F' : ℝ → ℂ), (∀ t, HasDerivAt F (F' t) t) → Continuous F' →
      (∫ t in (0 : ℝ)..Real.pi, w t * ((s + 1) * (Real.cos (2 * t) : ℂ) * F t +
        (Real.sin (2 * t) : ℂ) * F' t)) = -(s - 1) * ∫ t in (0 : ℝ)..Real.pi, w t * F t)
    (hUpper : ∀ (F F' : ℝ → ℂ), (∀ t, HasDerivAt F (F' t) t) → Continuous F' →
      (∫ t in (0 : ℝ)..Real.pi, w t * (((s + 1) / 2) * (Real.sin (2 * t) : ℂ) * F t +
        (Real.sin t : ℂ) ^ 2 * F' t)) = 0)
    (hparam : (ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α))
      (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 YH) = (s + 1)) :
    let P := normalizedPrincipalSeries I B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    let d := normalizedPrincipalSeriesLieAction I B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    ∀ f : P.toSubmodule,
      (∫ t in (0 : ℝ)..Real.pi, w t *
        (d (1 ⊗ₜ[ℝ] φ sl2H) f).val.val (r t : G)) =
          -(s - 1) *
            ∫ t in (0 : ℝ)..Real.pi, w t * f.val.val (r t : G) ∧
      (∫ t in (0 : ℝ)..Real.pi, w t *
        (d (1 ⊗ₜ[ℝ] φ sl2E) f).val.val (r t : G)) = 0 := by
  classical
  dsimp only
  intro f
  let P := normalizedPrincipalSeries I B K m logA
    (Representation.trivial ℂ M ℂ) roots ν
  let d := normalizedPrincipalSeriesLieAction I B K m logA
    (Representation.trivial ℂ M ℂ) roots ν
  let F : ℝ → ℂ := fun t ↦ f.val.val (r t : G)
  let L : ℝ → GroupLieAlgebra I G →L[ℝ] ℂ :=
    fun t ↦ mfderiv I 𝓘(ℝ, ℂ) (fun g : G ↦ f.val.val (g * (r t : G))) 1
  have hlogE := original_Borel_logarithm_normalized_upper_eq_zero I B IB hB
    R hR hRi logA hlog φ YH YE hYH hYE
  have hLH (t : ℝ) : L t (φ sl2H) = (s + 1) * F t := by
    have h := original_normalizedInducing_left_differential I B K IB hB m logA hlog
      roots ν f YH (r t : G)
    rw [hYH, hparam] at h
    exact h
  have hLE (t : ℝ) : L t (φ sl2E) = 0 := by
    have h := original_normalizedInducing_left_differential I B K IB hB m logA hlog
      roots ν f YE (r t : G)
    rw [hYE, hlogE, map_zero, zero_mul] at h
    exact h
  have hLZ (t : ℝ) : L t (normalizedRootGenerator φ) = deriv F t :=
    rootRotation_left_differential_eq_scalar_deriv I IK K.subtype hK φ r hr
      f.val.val f.property.1 t
  have hF : ContDiff ℝ ∞ F := (f.property.1.comp (hK.comp hr.1)).contDiff
  have hFd (t : ℝ) : HasDerivAt F (deriv F t) t :=
    (hF.differentiable (by simp) t).hasDerivAt
  have hFdc : Continuous (deriv F) := hF.continuous_deriv (by simp)
  have hact (X : GroupLieAlgebra I G) (t : ℝ) :
      (d (1 ⊗ₜ[ℝ] X) f).val.val (r t : G) =
        L t (LieGroups.lieAdjoint (I := I) (r t : G) X) := by
    let f' : (smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype
        (normalizedInducingRepresentation m logA
          (Representation.trivial ℂ M ℂ) roots ν)).toSubmodule := f
    have heval := differentiatedInducedAction_tmul_apply
      (I := I) K.subtype B.subtype
      (normalizedInducingRepresentation m logA (Representation.trivial ℂ M ℂ) roots ν)
      1 X f' (r t : G)
    change (d (1 ⊗ₜ[ℝ] X) f).val.val (r t : G) =
      (1 : ℂ) • rightTranslationDerivative I X f.val.val (r t : G) at heval
    rw [one_smul] at heval
    refine heval.trans ?_
    exact rightTranslationDerivative_eq_left_differential_adjoint I f.val.val
      f.property.1 X (r t : G)
  have hHformula (t : ℝ) :
      (d (1 ⊗ₜ[ℝ] φ sl2H) f).val.val (r t : G) =
        (((s + 1) * (Real.cos (2 * t) : ℂ)) * F t +
          (Real.sin (2 * t) : ℂ) * deriv F t) := by
    have hAd := (original_rootRotation_lieAdjoint_cartan_and_upper I IK
      K.subtype hK φ r hr Φ hΦ hdΦ t).1
    change LieGroups.lieAdjoint (I := I) (r t : G) (φ sl2H) =
      Real.cos (2 * t) • φ sl2H - (2 * Real.sin (2 * t)) • φ sl2E +
        Real.sin (2 * t) • normalizedRootGenerator φ at hAd
    rw [hact, hAd]
    simp only [map_add, map_sub, map_smul, hLH, hLE, hLZ, Algebra.smul_def]
    simp only [mul_zero, sub_zero]
    change (Real.cos (2 * t) : ℂ) * ((s + 1) * F t) +
      (Real.sin (2 * t) : ℂ) * deriv F t = _
    ring
  have hEformula (t : ℝ) :
      (d (1 ⊗ₜ[ℝ] φ sl2E) f).val.val (r t : G) =
        ((((s + 1) / 2) * (Real.sin (2 * t) : ℂ)) * F t +
          (Real.sin t : ℂ) ^ 2 * deriv F t) := by
    have hAd := (original_rootRotation_lieAdjoint_cartan_and_upper I IK
      K.subtype hK φ r hr Φ hΦ hdΦ t).2
    change LieGroups.lieAdjoint (I := I) (r t : G) (φ sl2E) =
      (Real.sin (2 * t) / 2) • φ sl2H + Real.cos (2 * t) • φ sl2E +
        (Real.sin t) ^ 2 • normalizedRootGenerator φ at hAd
    rw [hact, hAd]
    simp only [map_add, map_smul, hLH, hLE, hLZ, Algebra.smul_def]
    simp only [mul_zero, add_zero]
    change ((Real.sin (2 * t) / 2 : ℝ) : ℂ) *
        ((s + 1) * F t) +
      (((Real.sin t) ^ 2 : ℝ) : ℂ) * deriv F t = _
    simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  constructor
  · change (∫ t in (0 : ℝ)..Real.pi, w t *
        (d (1 ⊗ₜ[ℝ] φ sl2H) f).val.val (r t : G)) =
      -(s - 1) *
        ∫ t in (0 : ℝ)..Real.pi, w t * F t
    simp_rw [hHformula]
    exact hCartan F (deriv F) hFd hFdc
  · change (∫ t in (0 : ℝ)..Real.pi, w t *
        (d (1 ⊗ₜ[ℝ] φ sl2E) f).val.val (r t : G)) = 0
    simp_rw [hEformula]
    exact hUpper F (deriv F) hFd hFdc

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- At original normalized Cartan exponent 2n+2 the actual original
principal-series Cartan and upper-root actions satisfy the exact compact
even-sine-kernel differential identities. The upper-root character
vanishing and all actual original action formulas are derived.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_principalSeries_evenSineKernel_cartan_and_upper
    {E H EB HB EK HK G A M D : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G]
    [BoundarylessManifold I G]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [FiniteDimensional ℝ EB] [TopologicalSpace HB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (B K : Subgroup G) (IB : ModelWithCorners ℝ EB HB) (IK : ModelWithCorners ℝ EK HK)
    [ChartedSpace HB B] [LieGroup IB ∞ B] [BoundarylessManifold IB B]
    [ChartedSpace HK K] [LieGroup IK ∞ K]
    (hB : ContMDiff IB I ∞ (B.subtype : B → G))
    (hK : ContMDiff IK I ∞ (K.subtype : K → G))
    (R : G →* Dˣ) (hR : ContMDiff I 𝓘(ℝ, D) ∞ R) (hRi : Function.Injective R)
    (m : B →* M) (logA : B →* Multiplicative A)
    (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (r : ℝ → K) (hr : IsNormalizedRootRotation (IG := I) (IK := IK) K.subtype φ r)
    (Φ : RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ 1 X = φ (sl2TangentLieEquiv X))
    (YH YE : GroupLieAlgebra IB B)
    (hYH : mfderiv IB I B.subtype 1 YH = φ sl2H)
    (hYE : mfderiv IB I B.subtype 1 YE = φ sl2E)
    (n : ℕ)
    (hparam : (ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α))
      (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 YH) = ((2 * n + 2 : ℕ) : ℂ)) :
    let P := normalizedPrincipalSeries I B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    let d := normalizedPrincipalSeriesLieAction I B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    ∀ f : P.toSubmodule,
      (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
        (d (1 ⊗ₜ[ℝ] φ sl2H) f).val.val (r t : G)) =
          -((2 * n : ℕ) : ℂ) *
            ∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) * f.val.val (r t : G) ∧
      (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
        (d (1 ⊗ₜ[ℝ] φ sl2E) f).val.val (r t : G)) = 0 := by
  let s : ℂ := ((2 * n + 1 : ℕ) : ℂ)
  have hs₁ : s + 1 = ((2 * n + 2 : ℕ) : ℂ) := by dsimp [s]; push_cast; ring
  have hs₀ : s - 1 = ((2 * n : ℕ) : ℂ) := by dsimp [s]; push_cast; ring
  have hs₂ : (s + 1) / 2 = ((n + 1 : ℕ) : ℂ) := by dsimp [s]; push_cast; ring
  have h := original_principalSeries_rankOneKernel_cartan_and_upper_of_covariance
    I B K IB IK hB hK R hR hRi m logA hlog roots ν φ r hr Φ hΦ hdΦ YH YE hYH hYE
    s (fun t ↦ (Real.sin t : ℂ) ^ (2 * n))
    (fun F F' hF hF' ↦ by
      simpa only [hs₁, hs₀] using evenSineKernel_cartan_integral n F F' hF hF')
    (fun F F' hF hF' ↦ by
      simpa only [hs₂] using evenSineKernel_root_integral n F F' hF hF')
    (by rw [hs₁]; exact hparam)
  simpa only [hs₀] using h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- The original scalar principal-series Cartan and upper-root identities
for the exact sine kernel at a positive real parameter.

Blueprint: unitary_shimura.type_a_real_compact_rank_one_kernel
-/
theorem original_principalSeries_realSineKernel_cartan_and_upper
    {E H EB HB EK HK G A M D : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G]
    [BoundarylessManifold I G]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [FiniteDimensional ℝ EB] [TopologicalSpace HB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (B K : Subgroup G) (IB : ModelWithCorners ℝ EB HB) (IK : ModelWithCorners ℝ EK HK)
    [ChartedSpace HB B] [LieGroup IB ∞ B] [BoundarylessManifold IB B]
    [ChartedSpace HK K] [LieGroup IK ∞ K]
    (hB : ContMDiff IB I ∞ (B.subtype : B → G))
    (hK : ContMDiff IK I ∞ (K.subtype : K → G))
    (R : G →* Dˣ) (hR : ContMDiff I 𝓘(ℝ, D) ∞ R) (hRi : Function.Injective R)
    (m : B →* M) (logA : B →* Multiplicative A)
    (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (r : ℝ → K) (hr : IsNormalizedRootRotation (IG := I) (IK := IK) K.subtype φ r)
    (Φ : RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ 1 X = φ (sl2TangentLieEquiv X))
    (YH YE : GroupLieAlgebra IB B)
    (hYH : mfderiv IB I B.subtype 1 YH = φ sl2H)
    (hYE : mfderiv IB I B.subtype 1 YE = φ sl2E)
    (s : ℝ) (hs : 0 < s)
    (hparam : (ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α))
      (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 YH) = ((s + 1 : ℝ) : ℂ)) :
    let P := normalizedPrincipalSeries I B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    let d := normalizedPrincipalSeriesLieAction I B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    ∀ f : P.toSubmodule,
      (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) *
        (d (1 ⊗ₜ[ℝ] φ sl2H) f).val.val (r t : G)) =
          -((s - 1 : ℝ) : ℂ) *
            ∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) * f.val.val (r t : G) ∧
      (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) *
        (d (1 ⊗ₜ[ℝ] φ sl2E) f).val.val (r t : G)) = 0 := by
  have hs₁ : (s : ℂ) + 1 = ((s + 1 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_add, Complex.ofReal_one]
  have hs₀ : (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_one]
  have hs₂ : ((s : ℂ) + 1) / 2 = (((s + 1) / 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat]
  have h := original_principalSeries_rankOneKernel_cartan_and_upper_of_covariance
    I B K IB IK hB hK R hR hRi m logA hlog roots ν φ r hr Φ hΦ hdΦ YH YE hYH hYE
    (s : ℂ) (fun t ↦ ((Real.sin t ^ (s - 1) : ℝ) : ℂ))
    (fun F F' hF hF' ↦ by
      simpa only [hs₁, hs₀] using realSineKernel_cartan_integral hs F F' hF hF')
    (fun F F' hF hF' ↦ by
      simpa only [hs₂] using realSineKernel_root_integral hs F F' hF hF')
    (by rw [hs₁]; exact hparam)
  simpa only [hs₀] using h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- The rank-one kernel differential identities for a finite-dimensional
inducing representation, with discrete Cartan factor and the normalized
adjoint formulas.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem normalizedPrincipalSeries_evenSineKernel_cartan_and_upper_of_rotationAdjoint
    {E H EB HB EK HK G A M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G]
    [BoundarylessManifold I G]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [FiniteDimensional ℝ EB] [TopologicalSpace HB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V] [CompleteSpace V]
    (B K : Subgroup G) (IB : ModelWithCorners ℝ EB HB) (IK : ModelWithCorners ℝ EK HK)
    [ChartedSpace HB B] [LieGroup IB ∞ B] [BoundarylessManifold IB B]
    [ChartedSpace HK K] [LieGroup IK ∞ K]
    (hB : ContMDiff IB I ∞ (B.subtype : B → G))
    (hK : ContMDiff IK I ∞ (K.subtype : K → G))
    (m : B →* M) (hm : Continuous m) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M V)
    (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (r : ℝ → K) (hr : IsNormalizedRootRotation (IG := I) (IK := IK) K.subtype φ r)
    (hAdH : ∀ t : ℝ, LieGroups.lieAdjoint (I := I) (r t : G) (φ sl2H) =
      Real.cos (2 * t) • φ sl2H - (2 * Real.sin (2 * t)) • φ sl2E +
        Real.sin (2 * t) • normalizedRootGenerator φ)
    (hAdE : ∀ t : ℝ, LieGroups.lieAdjoint (I := I) (r t : G) (φ sl2E) =
      (Real.sin (2 * t) / 2) • φ sl2H + Real.cos (2 * t) • φ sl2E +
        (Real.sin t) ^ 2 • normalizedRootGenerator φ)
    (YH YE : GroupLieAlgebra IB B)
    (hYH : mfderiv IB I B.subtype 1 YH = φ sl2H)
    (hYE : mfderiv IB I B.subtype 1 YE = φ sl2E)
    (hlogE : mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 YE = 0)
    (n : ℕ)
    (hparam : (ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α))
      (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 YH) = ((2 * n + 2 : ℕ) : ℂ)) :
    let P := normalizedPrincipalSeries I B K m logA
      δ roots ν
    let d := normalizedPrincipalSeriesLieAction I B K m logA
      δ roots ν
    ∀ f : P.toSubmodule,
      (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) •
        (d (1 ⊗ₜ[ℝ] φ sl2H) f).val.val (r t : G)) =
          -((2 * n : ℕ) : ℂ) •
            ∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) • f.val.val (r t : G) ∧
      (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) •
        (d (1 ⊗ₜ[ℝ] φ sl2E) f).val.val (r t : G)) = 0 := by
  classical
  dsimp only
  intro f
  let P := normalizedPrincipalSeries I B K m logA
    δ roots ν
  let d := normalizedPrincipalSeriesLieAction I B K m logA
    δ roots ν
  let F : ℝ → V := fun t ↦ f.val.val (r t : G)
  let L : ℝ → GroupLieAlgebra I G →L[ℝ] V :=
    fun t ↦ mfderiv I 𝓘(ℝ, V) (fun g : G ↦ f.val.val (g * (r t : G))) 1
  have hLH (t : ℝ) : L t (φ sl2H) = ((2 * n + 2 : ℕ) : ℂ) • F t := by
    have h := original_normalizedInducing_left_differential_of_discrete_cartan I B K IB hB m logA δ hm hlog
      roots ν f YH (r t : G)
    change L t (mfderiv IB I B.subtype 1 YH) =
      (ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α))
        (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 YH) • F t at h
    rw [hYH, hparam] at h
    exact h
  have hLE (t : ℝ) : L t (φ sl2E) = 0 := by
    have h := original_normalizedInducing_left_differential_of_discrete_cartan I B K IB hB m logA δ hm hlog
      roots ν f YE (r t : G)
    change L t (mfderiv IB I B.subtype 1 YE) =
      (ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α))
        (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 YE) • F t at h
    rw [hYE, hlogE, map_zero, zero_smul] at h
    exact h
  have hLZ (t : ℝ) : L t (normalizedRootGenerator φ) = deriv F t :=
    rootRotation_left_differential_eq_scalar_deriv I IK K.subtype hK φ r hr
      f.val.val f.property.1 t
  have hF : ContDiff ℝ ∞ F := (f.property.1.comp (hK.comp hr.1)).contDiff
  have hFd (t : ℝ) : HasDerivAt F (deriv F t) t :=
    (hF.differentiable (by simp) t).hasDerivAt
  have hFdc : Continuous (deriv F) := hF.continuous_deriv (by simp)
  have hact (X : GroupLieAlgebra I G) (t : ℝ) :
      (d (1 ⊗ₜ[ℝ] X) f).val.val (r t : G) =
        L t (LieGroups.lieAdjoint (I := I) (r t : G) X) := by
    let f' : (smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype
        (normalizedInducingRepresentation m logA
          δ roots ν)).toSubmodule := f
    have heval := differentiatedInducedAction_tmul_apply
      (I := I) K.subtype B.subtype
      (normalizedInducingRepresentation m logA δ roots ν)
      1 X f' (r t : G)
    change (d (1 ⊗ₜ[ℝ] X) f).val.val (r t : G) =
      (1 : ℂ) • rightTranslationDerivative I X f.val.val (r t : G) at heval
    rw [one_smul] at heval
    refine heval.trans ?_
    exact rightTranslationDerivative_eq_left_differential_adjoint I f.val.val
      f.property.1 X (r t : G)
  have hscale (c : ℝ) (v : V) : c • v = (c : ℂ) • v :=
    (IsScalarTower.algebraMap_smul ℂ c v).symm
  have hHformula (t : ℝ) :
      (d (1 ⊗ₜ[ℝ] φ sl2H) f).val.val (r t : G) =
        ((((2 * n + 2 : ℕ) : ℂ) * (Real.cos (2 * t) : ℂ)) • F t +
          (Real.sin (2 * t) : ℂ) • deriv F t) := by
    rw [hact, hAdH]
    simp only [map_add, map_sub, map_smul, hLH, hLE, hLZ, smul_zero, sub_zero,
      hscale, smul_smul]
    rw [mul_comm (Real.cos (2 * t) : ℂ)]
  have hEformula (t : ℝ) :
      (d (1 ⊗ₜ[ℝ] φ sl2E) f).val.val (r t : G) =
        ((((n + 1 : ℕ) : ℂ) * (Real.sin (2 * t) : ℂ)) • F t +
          (Real.sin t : ℂ) ^ 2 • deriv F t) := by
    rw [hact, hAdE]
    simp only [map_add, map_smul, hLH, hLE, hLZ, smul_zero, add_zero, hscale,
      smul_smul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow]
    congr 2
    push_cast
    ring
  have hInt := evenSineKernel_cartan_and_root_integrals_vector n F (deriv F) hFd hFdc
  constructor
  · change (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) •
        (d (1 ⊗ₜ[ℝ] φ sl2H) f).val.val (r t : G)) =
      -((2 * n : ℕ) : ℂ) • ∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) • F t
    simp_rw [hHformula]
    exact hInt.1
  · change (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) •
        (d (1 ⊗ₜ[ℝ] φ sl2E) f).val.val (r t : G)) = 0
    simp_rw [hEformula]
    exact hInt.2

end Langlands.RealCoveringGroups

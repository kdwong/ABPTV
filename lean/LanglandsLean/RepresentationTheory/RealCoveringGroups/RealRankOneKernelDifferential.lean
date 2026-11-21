import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneKernelDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealRankOneVectorKernels

/-!
# Real rank-one covariance on the original principal series

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The actual normalized principal-series differential satisfies the
Cartan and positive-root integral identities for every real s > 0.
-/

noncomputable section

open LieAlgebra LieModule MeasureTheory
open scoped ContDiff Manifold TensorProduct Classical

namespace Langlands.RealCoveringGroups

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- The actual normalized principal-series differential satisfies the
Cartan and positive-root integral identities for every real s > 0.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem normalizedPrincipalSeries_realSineKernel_cartan_and_upper_of_rotationAdjoint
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
    {s : ℝ} (hs : 0 < s)
    (hparam : (ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α))
      (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 YH) = ((s + 1 : ℝ) : ℂ)) :
    let P := normalizedPrincipalSeries I B K m logA
      δ roots ν
    let d := normalizedPrincipalSeriesLieAction I B K m logA
      δ roots ν
    ∀ f : P.toSubmodule,
      (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
        (d (1 ⊗ₜ[ℝ] φ sl2H) f).val.val (r t : G)) =
          -((s - 1 : ℝ) : ℂ) •
            ∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) • f.val.val (r t : G) ∧
      (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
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
  have hLH (t : ℝ) : L t (φ sl2H) = ((s + 1 : ℝ) : ℂ) • F t := by
    have h := original_normalizedInducing_left_differential_of_discrete_cartan
      I B K IB hB m logA δ hm hlog roots ν f YH (r t : G)
    change L t (mfderiv IB I B.subtype 1 YH) =
      (ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α))
        (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 YH) • F t at h
    rw [hYH, hparam] at h
    exact h
  have hLE (t : ℝ) : L t (φ sl2E) = 0 := by
    have h := original_normalizedInducing_left_differential_of_discrete_cartan
      I B K IB hB m logA δ hm hlog roots ν f YE (r t : G)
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
        ((((s + 1 : ℝ) : ℂ) * (Real.cos (2 * t) : ℂ)) • F t +
          (Real.sin (2 * t) : ℂ) • deriv F t) := by
    rw [hact, hAdH]
    simp only [map_add, map_sub, map_smul, hLH, hLE, hLZ, smul_zero, sub_zero,
      hscale, smul_smul]
    rw [mul_comm (Real.cos (2 * t) : ℂ)]
  have hEformula (t : ℝ) :
      (d (1 ⊗ₜ[ℝ] φ sl2E) f).val.val (r t : G) =
        (((((s + 1) / 2 : ℝ) : ℂ) * (Real.sin (2 * t) : ℂ)) • F t +
          (Real.sin t : ℂ) ^ 2 • deriv F t) := by
    rw [hact, hAdE]
    simp only [map_add, map_smul, hLH, hLE, hLZ, smul_zero, add_zero, hscale,
      smul_smul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow]
    congr 2
    push_cast
    ring
  have hInt := realSineKernel_cartan_and_root_integrals_vector hs F (deriv F) hFd hFdc
  constructor
  · change (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
        (d (1 ⊗ₜ[ℝ] φ sl2H) f).val.val (r t : G)) =
      -((s - 1 : ℝ) : ℂ) • ∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) • F t
    simp_rw [hHformula]
    exact hInt.1
  · change (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
        (d (1 ⊗ₜ[ℝ] φ sl2E) f).val.val (r t : G)) = 0
    simp_rw [hEformula]
    exact hInt.2


end Langlands.RealCoveringGroups

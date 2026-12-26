import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneKernelDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelIntertwinerCriterion

/-!
# Lie intertwining for the real rank-one integral

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The Borel intertwining criterion gives full complex Lie intertwining
from the original real sine kernel and the Borel decomposition.
-/

noncomputable section

open LieAlgebra LieModule MeasureTheory
open scoped ContDiff Manifold TensorProduct Classical

namespace Langlands.RealCoveringGroups

/-!
## Real rank-one covariance on the original principal series

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The actual normalized principal-series differential satisfies the
Cartan and positive-root integral identities for every real s > 0.
-/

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

attribute [local instance] finiteDimensionalGroupLieAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7200000 in
/-- The Borel intertwining criterion gives full complex Lie intertwining
from the original real sine kernel and the Borel decomposition.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem realSineKernel_intertwines_lieAction_of_borel_decomposition
    {E H EB HB EK HK G A M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G]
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
    (hBK : ∀ g : G, ∃ b : B, ∃ k : K, (b : G) * (k : G) = g)
    (hsum : Function.Surjective ((mfderiv IB I B.subtype 1).coprod (mfderiv IK I K.subtype 1)))
    (m : B →* M) (hm : Continuous m) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M V)
    (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν η : A →ₗ[ℝ] ℂ)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (r : ℝ → K) (hr : IsNormalizedRootRotation (IG := I) (IK := IK) K.subtype φ r)
    (hAdH : ∀ t : ℝ, LieGroups.lieAdjoint (I := I) (r t : G) (φ sl2H) =
      Real.cos (2 * t) • φ sl2H - (2 * Real.sin (2 * t)) • φ sl2E +
        Real.sin (2 * t) • normalizedRootGenerator φ)
    (hAdE : ∀ t : ℝ, LieGroups.lieAdjoint (I := I) (r t : G) (φ sl2E) =
      (Real.sin (2 * t) / 2) • φ sl2H + Real.cos (2 * t) • φ sl2E +
        Real.sin t ^ 2 • normalizedRootGenerator φ)
    (YH YE : GroupLieAlgebra IB B)
    (hYH : mfderiv IB I B.subtype 1 YH = φ sl2H)
    (hYE : mfderiv IB I B.subtype 1 YE = φ sl2E)
    (C S : Submodule ℝ (GroupLieAlgebra IB B))
    (hspan : ∀ Y : GroupLieAlgebra IB B, ∃ (a b : ℝ) (Z W : GroupLieAlgebra IB B),
      Z ∈ C ∧ W ∈ S ∧ Y = a • YH + b • YE + Z + W)
    (hfix : ∀ Z ∈ C, ∀ t : ℝ, LieGroups.lieAdjoint (I := I) (r t : G)
      (mfderiv IB I B.subtype 1 Z) = mfderiv IB I B.subtype 1 Z)
    (hpres : ∀ W ∈ S, ∀ t : ℝ, ∃ Y : GroupLieAlgebra IB B,
      LieGroups.lieAdjoint (I := I) (r t : G) (mfderiv IB I B.subtype 1 W) =
        mfderiv IB I B.subtype 1 Y ∧
      mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y = 0)
    (hlogS : ∀ W ∈ S, mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 W = 0)
    (hlogE : mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 YE = 0)
    (hparamC : ∀ Z ∈ C, ν (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Z) =
      η (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Z))
    {s : ℝ} (hs : 0 < s) :
    let ρ₀ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α)
    let Dlog := mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1
    let P := normalizedPrincipalSeries I B K m logA δ roots ν
    let Q := normalizedPrincipalSeries I B K m logA δ roots η
    let dP := normalizedPrincipalSeriesLieAction I B K m logA δ roots ν
    let dQ := normalizedPrincipalSeriesLieAction I B K m logA δ roots η
    (ν + ρ₀) (Dlog YH) = ((s + 1 : ℝ) : ℂ) →
    (η + ρ₀) (Dlog YH) = -((s - 1 : ℝ) : ℂ) →
    ∀ (L : V →ₗ[ℂ] V) (T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation),
      (∀ f : P.toSubmodule, (T f).val.val (1 : G) =
        L (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) • f.val.val (r t : G))) →
      ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) (f : P.toSubmodule), T (dP X f) = dQ X (T f) := by
  intro ρ₀ Dlog P Q dP dQ hν hη L T hT
  let j : GroupLieAlgebra IB B →L[ℝ] GroupLieAlgebra I G := mfderiv IB I B.subtype 1
  apply differentiatedInduction_intertwining_of_borel_identity_evaluation
    I B K IB IK hK hBK hsum
    (normalizedInducingRepresentation m logA δ roots ν)
    (normalizedInducingRepresentation m logA δ roots η) T
  intro Y f
  let ev : Q.toSubmodule →ₗ[ℂ] V := {
    toFun := fun v ↦ v.val.val (1 : G)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  let evT : P.toSubmodule →ₗ[ℂ] V := ev.comp T.toLinearMap
  let l : GroupLieAlgebra IB B →ₗ[ℝ] V := {
    toFun := fun X ↦ evT (dP (1 ⊗ₜ[ℝ] j X) f) - ev (dQ (1 ⊗ₜ[ℝ] j X) (T f))
    map_add' := fun X Z ↦ by
      simp only [map_add, TensorProduct.tmul_add, LinearMap.add_apply]
      abel
    map_smul' := fun c X ↦ by
      have htmul : (1 : ℂ) ⊗ₜ[ℝ] (c • j X) = (c : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] j X) := by
        simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Complex.real_smul,
          smul_eq_mul, mul_one]
      simp only [map_smul, RingHom.id_apply, htmul, LinearMap.smul_apply]
      rw [← smul_sub]
      exact (IsScalarTower.algebraMap_smul ℂ c
        (evT (dP (1 ⊗ₜ[ℝ] j X) f) - ev (dQ (1 ⊗ₜ[ℝ] j X) (T f)))) }
  have hleft (X : GroupLieAlgebra I G) (Z : GroupLieAlgebra IB B) (t : ℝ)
      (hZ : LieGroups.lieAdjoint (I := I) (r t : G) X = j Z) :
      (dP (1 ⊗ₜ[ℝ] X) f).val.val (r t : G) = (ν + ρ₀) (Dlog Z) • f.val.val (r t : G) := by
    have hv := differentiatedInducedAction_tmul_apply (I := I) K.subtype B.subtype
      (normalizedInducingRepresentation m logA δ roots ν) 1 X f (r t : G)
    change (dP (1 ⊗ₜ[ℝ] X) f).val.val (r t : G) =
      (1 : ℂ) • rightTranslationDerivative I X f.val.val (r t : G) at hv
    rw [one_smul] at hv
    have ha := rightTranslationDerivative_eq_left_differential_adjoint I
      f.val.val f.property.1 X (r t : G)
    rw [hZ] at ha
    exact hv.trans (ha.trans
      (original_normalizedInducing_left_differential_of_discrete_cartan
        I B K IB hB m logA δ hm hlog roots ν f Z (r t : G)))
  have htarget (Z : GroupLieAlgebra IB B) :
      (dQ (1 ⊗ₜ[ℝ] j Z) (T f)).val.val (1 : G) =
        (η + ρ₀) (Dlog Z) • (T f).val.val (1 : G) :=
    original_normalizedPrincipalSeries_borel_identity_value_of_discrete_cartan
      I B K IB hB m logA δ hm hlog roots η (T f) Z
  have hInt := normalizedPrincipalSeries_realSineKernel_cartan_and_upper_of_rotationAdjoint
    I B K IB IK hB hK m hm logA δ hlog roots ν φ r hr hAdH hAdE YH YE hYH hYE hlogE hs hν f
  have hlH : l YH = 0 := by
    change (T (dP (1 ⊗ₜ[ℝ] j YH) f)).val.val (1 : G) -
      (dQ (1 ⊗ₜ[ℝ] j YH) (T f)).val.val (1 : G) = 0
    rw [htarget, hη, hT, hT]
    change j YH = φ sl2H at hYH
    rw [hYH, hInt.1, map_smul, sub_self]
  have hlE : l YE = 0 := by
    change (T (dP (1 ⊗ₜ[ℝ] j YE) f)).val.val (1 : G) -
      (dQ (1 ⊗ₜ[ℝ] j YE) (T f)).val.val (1 : G) = 0
    have hE0 : Dlog YE = 0 := hlogE
    rw [htarget, hE0, map_zero, zero_smul, hT]
    change j YE = φ sl2E at hYE
    rw [hYE, hInt.2, map_zero, sub_self]
  have hlC (Z : GroupLieAlgebra IB B) (hZ : Z ∈ C) : l Z = 0 := by
    have he : (η + ρ₀) (Dlog Z) = (ν + ρ₀) (Dlog Z) := by
      rw [LinearMap.add_apply, LinearMap.add_apply, hparamC Z hZ]
    change (T (dP (1 ⊗ₜ[ℝ] j Z) f)).val.val (1 : G) -
      (dQ (1 ⊗ₜ[ℝ] j Z) (T f)).val.val (1 : G) = 0
    rw [htarget, he, hT, hT]
    simp_rw [fun t ↦ hleft (j Z) Z t (hfix Z hZ t)]
    simp_rw [smul_comm (((Real.sin _ ^ (s - 1) : ℝ) : ℂ)) ((ν + ρ₀) (Dlog Z))]
    rw [intervalIntegral.integral_smul, map_smul, sub_self]
  have hlS (W : GroupLieAlgebra IB B) (hW : W ∈ S) : l W = 0 := by
    have hz (t : ℝ) : (dP (1 ⊗ₜ[ℝ] j W) f).val.val (r t : G) = 0 := by
      obtain ⟨Z, hZ, hz⟩ := hpres W hW t
      have h := hleft (j W) Z t hZ
      change Dlog Z = 0 at hz
      simpa only [hz, map_zero, zero_smul] using h
    have hlogW : Dlog W = 0 := hlogS W hW
    change (T (dP (1 ⊗ₜ[ℝ] j W) f)).val.val (1 : G) -
      (dQ (1 ⊗ₜ[ℝ] j W) (T f)).val.val (1 : G) = 0
    rw [htarget, hlogW, map_zero, zero_smul, hT]
    simp only [hz, smul_zero, intervalIntegral.integral_zero, map_zero, sub_self]
  obtain ⟨a, b, Z, W, hZ, hW, hY⟩ := hspan Y
  have hy : l Y = 0 := by rw [hY, map_add, map_add, map_add, map_smul, map_smul,
    hlH, hlE, hlC Z hZ, hlS W hW, smul_zero, smul_zero, add_zero, add_zero, add_zero]
  exact sub_eq_zero.mp hy

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactRankOneIntegral
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CorootReflectionRealPoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelIntertwinerCriterion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanRootKernelRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneKernelDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootRotationSubspace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootParameterCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.VectorCharacterRootDifferential

import LanglandsLean.RepresentationTheory.RealCoveringGroups.IwasawaInclusionDifferentials

/-!
# Simple-root Lie intertwining on the covering principal series

The compact integral satisfies the Lie intertwining equations at positive
odd coroot parameters, using the differential of the covering projection
and the normalized inducing logarithm.

Home node: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/

noncomputable section

open LieAlgebra LieModule MeasureTheory
open scoped ContDiff Manifold TensorProduct Classical

namespace Langlands.RealCoveringGroups

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance coveringRankOneLieFinite
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group G] [TopologicalSpace G] [ChartedSpace H G] :
    FiniteDimensional ℝ (GroupLieAlgebra I G) := by
  change FiniteDimensional ℝ E
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7200000 in
/-- The rank-one compact integral intertwines the complex Lie actions
when the Borel differential is decomposed into the normalized rank-one
directions, the fixed Cartan directions, and the preserved nilradical.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem evenSineKernel_intertwines_lieAction_of_borel_decomposition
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
    (n : ℕ) :
    let ρ₀ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α)
    let Dlog := mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1
    let P := normalizedPrincipalSeries I B K m logA δ roots ν
    let Q := normalizedPrincipalSeries I B K m logA δ roots η
    let dP := normalizedPrincipalSeriesLieAction I B K m logA δ roots ν
    let dQ := normalizedPrincipalSeriesLieAction I B K m logA δ roots η
    (ν + ρ₀) (Dlog YH) = ((2 * n + 2 : ℕ) : ℂ) →
    (η + ρ₀) (Dlog YH) = -((2 * n : ℕ) : ℂ) →
    ∀ (L : V →ₗ[ℂ] V) (T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation),
      (∀ f : P.toSubmodule, (T f).val.val (1 : G) =
        L (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) • f.val.val (r t : G))) →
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
  have hInt := normalizedPrincipalSeries_evenSineKernel_cartan_and_upper_of_rotationAdjoint
    I B K IB IK hB hK m hm logA δ hlog roots ν φ r hr hAdH hAdE YH YE hYH hYE hlogE n hν f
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
    simp_rw [smul_comm ((Real.sin _ : ℂ) ^ (2 * n)) ((ν + ρ₀) (Dlog Z))]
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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 10500000 in
/-- The rank-one compact integral for the normalized covering principal
series intertwines the Lie algebra actions at a positive odd simple-coroot
parameter and its reflection. The Cartan and nilradical comparisons are
made through the differential of the covering projection.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem covering_rankOne_integral_intertwines_lieAction
    {E EG EB EK G G₀ A M V D : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [Group G₀] [TopologicalSpace G₀] [T2Space G₀] [ChartedSpace EG G₀]
    [LieGroup 𝓘(ℝ, EG) ∞ G₀]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V] [CompleteSpace V]
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (B K : Subgroup G)
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, E) ∞ B.subtype)
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, E) ∞ K.subtype)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EK) ∞ k)
    (q : G →* G₀) (hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EG) ∞ q)
    (e : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G₀)
    (he : ∀ X, e X = LieGroups.homLieDifferential (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, EG)) q X)
    (R : G₀ →* Dˣ) (hR : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, D) ∞ R) (hRi : Function.Injective R)
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G₀)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G₀))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G₀)]
    (ϑ : GroupLieAlgebra 𝓘(ℝ, EG) G₀ ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G₀)
    (ha : ∀ X : a, ϑ (X : GroupLieAlgebra 𝓘(ℝ, EG) G₀) =
      -(X : GroupLieAlgebra 𝓘(ℝ, EG) G₀))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G₀)
    (hφ : ∀ α, φ α ≠ 0) (hH : ∀ α, φ α sl2H ∈ a)
    (hE : ∀ α, φ α sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, EG) G₀) (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = ϑ (φ α X))
    (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      (q.comp B.subtype)).toLinearMap.range = a.toSubmodule ⊔
      (⨆ β : {β : a.root // 0 < β.1 H₀}, (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
    (m : B →* M) (hm : Continuous m) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M V)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (c₀ : a ≃ₗ[ℝ] A)
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) B)
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (q.comp B.subtype) 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun y : B ↦ (logA y).toAdd) 1 Y =
        c₀ ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (q.comp B.subtype) 1 Y, hY⟩)
    (α : a.root)
    (hSimple : IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H₀} α)
    (r : ℝ → K)
    (hr : IsNormalizedRootRotation (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK))
      (q.comp K.subtype) (φ α) r)
    (Φ : RealCoveringGroup.RealSL 2 →* G₀)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) Φ 1 X = φ α (sl2TangentLieEquiv X))
    (ν : A →ₗ[ℝ] ℂ) (n : ℕ)
    (hν : ν (c₀ ⟨φ α sl2H, hH α⟩) = ((2 * n + 1 : ℕ) : ℂ)) :
    let roots := (Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀)).image
      (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
    let Hα := c₀ ⟨φ α sl2H, hH α⟩
    let αA := (α.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap
    let η := ν - ν Hα • (Algebra.linearMap ℝ ℂ).comp αA
    let P := normalizedPrincipalSeries 𝓘(ℝ, E) B K m logA δ roots ν
    let Q := normalizedPrincipalSeries 𝓘(ℝ, E) B K m logA δ roots η
    let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m logA δ roots ν
    let dQ := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m logA δ roots η
    ∀ (L : V →ₗ[ℂ] V) (T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation),
      (∀ f : P.toSubmodule, (T f).val.val (1 : G) =
        L (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) • f.val.val (r t : G))) →
      ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) (f : P.toSubmodule),
        T (dP X f) = dQ X (T f) := by
  intro roots Hα αA η P Q dP dQ L T hT
  classical
  let I := 𝓘(ℝ, E)
  let I₀ := 𝓘(ℝ, EG)
  let IB := 𝓘(ℝ, EB)
  let IK := 𝓘(ℝ, EK)
  let L₀ := GroupLieAlgebra I₀ G₀
  let : CompleteSpace EB := FiniteDimensional.complete ℝ EB
  let qB := q.comp B.subtype
  let hqB : ContMDiff IB I₀ ∞ qB := hq.comp hB
  let j := LieGroups.homLieHom (I := IB) (J := I₀) qB hqB
  let dB : GroupLieAlgebra IB B →L[ℝ] GroupLieAlgebra I G := mfderiv IB I B.subtype 1
  have hjcomp (Y : GroupLieAlgebra IB B) : j Y = e (dB Y) := by
    change LieGroups.homLieDifferential (I := IB) (J := I₀) (q.comp B.subtype) Y =
      e (LieGroups.homLieDifferential (I := IB) (J := I) B.subtype Y)
    rw [he, LieGroups.homLieDifferential_comp B.subtype q hB hq]
    rfl
  let : Finite B.subtype.ker := by
    rw [Subgroup.ker_subtype]
    infer_instance
  have hdBi : Function.Injective dB := injective_mfderiv_of_finite_ker B.subtype hB
  have hj : Function.Injective j := by
    intro Y Z hYZ
    exact hdBi (e.injective ((hjcomp Y).symm.trans (hYZ.trans (hjcomp Z))))
  have hαH := original_normalized_root_cartan_pairing_two a ϑ ha α
    (φ α) (hφ α) (hH α) (hE α) (hτ α)
  obtain ⟨YH, YE, hYH, hYE, hspan⟩ := exists_borel_rank_one_decomposition
    a H₀ α hSimple.1 (φ α) (hφ α) (hH α) hαH (hE α) j.toLinearMap hj hBimage
  let C := ((LinearMap.ker (α.1 : a →ₗ[ℝ] ℝ)).map a.incl.toLinearMap).comap j.toLinearMap
  let S₀ : Submodule ℝ L₀ := ⨆ β : {β : a.root // 0 < β.1 H₀ ∧ β ≠ α},
    (rootSpace a (β.1.1 : a → ℝ)).toSubmodule
  let S := S₀.comap j.toLinearMap
  let N : Submodule ℝ L₀ := ⨆ β : {β : a.root // 0 < β.1 H₀},
    (rootSpace a (β.1.1 : a → ℝ)).toSubmodule
  let Dlog : GroupLieAlgebra IB B →ₗ[ℝ] A :=
    (mfderiv IB 𝓘(ℝ, A) (fun y : B ↦ (logA y).toAdd) 1).toLinearMap
  let ψ := e.symm.toLieHom.comp (φ α)
  have hψ (X) : e (ψ X) = φ α X := e.apply_symm_apply (φ α X)
  have hYH' : dB YH = ψ sl2H := e.injective ((hjcomp YH).symm.trans (hYH.trans (hψ _).symm))
  have hYE' : dB YE = ψ sl2E := e.injective ((hjcomp YE).symm.trans (hYE.trans (hψ _).symm))
  obtain ⟨hr', hAd⟩ := covering_rootRotation_lieAdjoint_cartan_and_upper
    I I₀ IK K.subtype hK q hq e he (φ α) r hr Φ hΦ hdΦ
  have hAdq (t : ℝ) (X : GroupLieAlgebra I G) :
      e (LieGroups.lieAdjoint (I := I) (r t : G) X) =
        LieGroups.lieAdjoint (I := I₀) (q (r t : G)) (e X) := by
    rw [he, he X]
    exact LieGroups.homLieDifferential_adjoint q hq (r t : G) X
  let RB := R.comp qB
  have hRB : ContMDiff IB 𝓘(ℝ, D) ∞ RB := hR.comp hqB
  let : Finite R.ker := by rw [MonoidHom.ker_eq_bot R hRi]; infer_instance
  have hRd : Function.Injective (LieGroups.homLieDifferential (I := I₀) (J := 𝓘(ℝ, D)) R) :=
    injective_mfderiv_of_finite_ker R hR
  have hRBd : Function.Injective (LieGroups.homLieDifferential (I := IB) (J := 𝓘(ℝ, D)) RB) := by
    change Function.Injective (LieGroups.homLieDifferential (I := IB) (J := 𝓘(ℝ, D)) (R.comp qB))
    rw [LieGroups.homLieDifferential_comp qB R hqB hR]
    exact hRd.comp hj
  have hDlog (Y Z : GroupLieAlgebra IB B) : Dlog ⁅Y, Z⁆ = 0 :=
    vectorCharacter_mfderiv_lie_eq_zero IB RB hRB hRBd logA hlog Y Z
  have hlogN (Y : GroupLieAlgebra IB B) (hY : j Y ∈ N) : Dlog Y = 0 :=
    linearCharacter_eq_zero_of_ambient_positive_root_sum j hj Dlog hDlog a H₀ hBimage Y hY
  have hSN : S₀ ≤ N := iSup_le fun β ↦ le_iSup_of_le
    (⟨β.1, β.property.1⟩ : {β : a.root // 0 < β.1 H₀}) le_rfl
  have hjrange : j.toLinearMap.range = a.toSubmodule ⊔ N := hBimage
  have hNB : N ≤ j.toLinearMap.range := by rw [hjrange]; exact le_sup_right
  have hlogS (W : GroupLieAlgebra IB B) (hW : W ∈ S) : Dlog W = 0 :=
    hlogN W (hSN hW)
  have hlogE : Dlog YE = 0 := by
    apply hlogN
    change j YE = φ α sl2E at hYE
    rw [hYE]
    exact (le_iSup_of_le (⟨α, hSimple.1⟩ : {β : a.root // 0 < β.1 H₀}) le_rfl :
      (rootSpace a (α.1 : a → ℝ)).toSubmodule ≤ N)
        (weightSpace_le_genWeightSpace _ _ (hE α))
  have hpres (W : GroupLieAlgebra IB B) (hW : W ∈ S) (t : ℝ) :
      ∃ Y : GroupLieAlgebra IB B,
        LieGroups.lieAdjoint (I := I) (r t : G) (dB W) = dB Y ∧ Dlog Y = 0 := by
    have h := projected_simple_rootRotation_preserves_other_positive_root_sum I₀ IK
      (q.comp K.subtype) (hq.comp hK) R hR hRi a ϑ ha φ hφ hH hE hτ H₀ hreg α hSimple
        r hr (j W) hW t
    obtain ⟨Y, hY⟩ := hNB (hSN h)
    change j Y = LieGroups.lieAdjoint (I := I₀) (q (r t : G)) (j W) at hY
    refine ⟨Y, e.injective ?_, hlogN Y (hY.symm ▸ hSN h)⟩
    change e (LieGroups.lieAdjoint (I := I) (r t : G) (dB W)) = e (dB Y)
    rw [hAdq, ← hjcomp, ← hjcomp, hY]
  have hC (Z : GroupLieAlgebra IB B) (hZ : Z ∈ C) :
      ∃ X : a, α.1 X = 0 ∧ (X : L₀) = j Z := hZ
  have hfix (Z : GroupLieAlgebra IB B) (hZ : Z ∈ C) (t : ℝ) :
      LieGroups.lieAdjoint (I := I) (r t : G) (dB Z) = dB Z := by
    obtain ⟨X, hX, heq⟩ := hC Z hZ
    apply e.injective
    change e (LieGroups.lieAdjoint (I := I) (r t : G) (dB Z)) = e (dB Z)
    rw [hAdq, ← hjcomp, ← heq]
    exact projected_rootRotation_fixes_cartan_root_kernel I₀ IK
      (q.comp K.subtype) (hq.comp hK) R hR hRi a ϑ ha
        (α.1 : a →ₗ[ℝ] ℝ) (φ α) (hE α) (hτ α) r hr X hX t
  have hDlogC (Z : GroupLieAlgebra IB B) (X : a) (hZ : j Z = (X : L₀)) :
      Dlog Z = c₀ X := by
    have hmem : j Z ∈ a := hZ.symm ▸ X.property
    exact (hlogCartan Z hmem).trans (congrArg c₀ (Subtype.ext hZ))
  have hparamC (Z : GroupLieAlgebra IB B) (hZ : Z ∈ C) : ν (Dlog Z) = η (Dlog Z) := by
    obtain ⟨X, hX, heq⟩ := hC Z hZ
    rw [hDlogC Z X heq.symm]
    change ν (c₀ X) = ν (c₀ X) - ν Hα * (α.1 (c₀.symm (c₀ X)) : ℂ)
    rw [c₀.symm_apply_apply, hX, Complex.ofReal_zero, mul_zero, sub_zero]
  have hlogH : Dlog YH = Hα := hDlogC YH ⟨φ α sl2H, hH α⟩ hYH
  let ρ₀ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ β ∈ roots, β)
  obtain ⟨htwo, hρ, _⟩ := original_simple_root_normalized_parameter_coordinates
    a ϑ ha φ hφ hH hE hτ H₀ hreg c₀ α hSimple
  have hsource : (ν + ρ₀) (Dlog YH) = ((2 * n + 2 : ℕ) : ℂ) := by
    rw [hlogH, LinearMap.add_apply, hν, hρ]
    push_cast
    ring
  have htarget : (η + ρ₀) (Dlog YH) = -((2 * n : ℕ) : ℂ) := by
    rw [hlogH]
    change (ν Hα - ν Hα * (αA Hα : ℂ)) + ρ₀ Hα = _
    rw [htwo, hν, hρ]
    push_cast
    ring
  have hsum := surjective_tangent_sum_of_smooth_product_factors B K hB hK b k hBK hb hk
  exact evenSineKernel_intertwines_lieAction_of_borel_decomposition
    I B K IB IK hB hK (fun g ↦ ⟨b g, k g, hBK g⟩) hsum m hm logA δ hlog roots ν η
      ψ r hr' (fun t ↦ (hAd t).1) (fun t ↦ (hAd t).2)
      YH YE hYH' hYE' C S hspan hfix hpres hlogS hlogE hparamC n
      hsource htarget L T hT

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5700000 in
/-- The quarter-rotation-normalized compact integral is a joint intertwiner
at each positive odd simple-coroot parameter and acts by a nonzero scalar
on the pseudospherical compact type.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem exists_covering_pseudospherical_simple_root_integral_intertwiner
    {E EG EB EK G G₀ A M V D : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [Group G₀] [TopologicalSpace G₀] [T2Space G₀] [ChartedSpace EG G₀]
    [LieGroup 𝓘(ℝ, EG) ∞ G₀]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V] [CompleteSpace V]
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (B K : Subgroup G)
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, E) ∞ B.subtype)
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, E) ∞ K.subtype)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EK) ∞ k)
    (q : G →* G₀) (hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EG) ∞ q)
    (e : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G₀)
    (he : ∀ X, e X = LieGroups.homLieDifferential (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, EG)) q X)
    (R : G₀ →* Dˣ) (hR : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, D) ∞ R) (hRi : Function.Injective R)
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G₀)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G₀))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G₀)]
    (ϑ : GroupLieAlgebra 𝓘(ℝ, EG) G₀ ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G₀)
    (ha : ∀ X : a, ϑ (X : GroupLieAlgebra 𝓘(ℝ, EG) G₀) =
      -(X : GroupLieAlgebra 𝓘(ℝ, EG) G₀))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G₀)
    (hφ : ∀ α, φ α ≠ 0) (hH : ∀ α, φ α sl2H ∈ a)
    (hE : ∀ α, φ α sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, EG) G₀) (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = ϑ (φ α X))
    (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      (q.comp B.subtype)).toLinearMap.range = a.toSubmodule ⊔
      (⨆ β : {β : a.root // 0 < β.1 H₀}, (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
    (m : B →* M) (hm : Continuous m) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M V) (μ : Representation ℂ K V)
    (hlogM : logA.comp (K.subtype.subgroupComap B) = 1)
    (hres : δ.comp (m.comp (K.subtype.subgroupComap B)) =
      μ.comp (B.comap K.subtype).subtype)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (c₀ : a ≃ₗ[ℝ] A)
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) B)
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (q.comp B.subtype) 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun y : B ↦ (logA y).toAdd) 1 Y =
        c₀ ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (q.comp B.subtype) 1 Y, hY⟩)
    (α : a.root)
    (hSimple : IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H₀} α)
    (r : ℝ → K)
    (hr : IsNormalizedRootRotation (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK))
      (q.comp K.subtype) (φ α) r)
    (hpi : r Real.pi ∈ B.comap K.subtype)
    (hconj : ∀ x : B.comap K.subtype,
      (∀ t : ℝ, r t * (x : K) = (x : K) * r t) ∨
      (∀ t : ℝ, r t * (x : K) = (x : K) * r (-t)))
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) (inferInstance : Module.Finite ℂ V) μ)
    (h4 : r (4 * Real.pi) = 1)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance μ hμ
      (rootCompactGenerator (I := 𝓘(ℝ, EK)) r hr.2.1)).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (h2 : r (2 * Real.pi) = 1 ∨ ∀ v : V, μ (r (2 * Real.pi)) v = -v)
    (Φ : RealCoveringGroup.RealSL 2 →* G₀)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) Φ 1 X = φ α (sl2TangentLieEquiv X))
    (ν : A →ₗ[ℝ] ℂ) (n : ℕ)
    (hν : ν (c₀ ⟨φ α sl2H, hH α⟩) = ((2 * n + 1 : ℕ) : ℂ)) :
    let roots := (Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀)).image
      (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
    let Hα := c₀ ⟨φ α sl2H, hH α⟩
    let αA := (α.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap
    let η := ν - ν Hα • (Algebra.linearMap ℝ ℂ).comp αA
    let P := normalizedPrincipalSeries 𝓘(ℝ, E) B K m logA δ roots ν
    let Q := normalizedPrincipalSeries 𝓘(ℝ, E) B K m logA δ roots η
    let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m logA δ roots ν
    let dQ := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m logA δ roots η

    ∃ c : ℂ, c ≠ 0 ∧
      ∃ T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation,
        (∀ (f : P.toSubmodule) (u : K), (T f).val.val (u : G) =
          μ (r (-(Real.pi / 2))) (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) •
            f.val.val ((r t * u : K) : G))) ∧
        (∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) (f : P.toSubmodule),
          T (dP X f) = dQ X (T f)) ∧
        ∀ (f : P.toSubmodule) (g : Q.toSubmodule) (w : V),
          (∀ u : K, f.val.val (u : G) = μ u w) →
          (∀ u : K, g.val.val (u : G) = μ u w) → T f = c • g := by
  intro roots Hα αA η P Q dP dQ
  obtain ⟨c, hc, T, hT, hμT⟩ := exists_pseudospherical_principalSeries_compact_kernel
    B K m logA hm hlog δ μ hlogM hres b k hBK hb hk roots r hr.1 hr.2.1 hr.2.2.1
      hpi hconj hμ h4 hlevel h2 ν η n
  refine ⟨c, hc, T, hT, ?_, hμT⟩
  exact covering_rankOne_integral_intertwines_lieAction
    B K hB hK b k hBK hb hk q hq e he R hR hRi a ϑ ha φ hφ hH hE hτ H₀ hreg hBimage
    m hm logA δ hlog c₀ hlogCartan α hSimple r hr Φ hΦ hdΦ ν n hν
    (μ (r (-(Real.pi / 2)))) T (fun f ↦ by
      simpa only [mul_one, Subgroup.coe_one] using hT f (1 : K))

end Langlands.RealCoveringGroups

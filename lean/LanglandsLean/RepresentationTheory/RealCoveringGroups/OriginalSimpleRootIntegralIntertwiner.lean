import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrincipalSeriesCompactKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootParameterCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPositiveRootInducingDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneKernelDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalOtherPositiveKernelDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanRootKernelRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelIntertwinerCriterion
import Mathlib.Tactic

/-!
# Full original simple-root integral intertwining

Construct the actual compact integral between the original source and
reflected principal series. The difference of its original infinitesimal
identity evaluations is a real linear functional on the actual original
tangent Lie algebra. Its original Cartan, selected upper-root and other
positive-root values vanish by the original integral theorems. The
original Borel image and actual Iwasawa tangent sum give full original
complex Lie intertwining, with the same nonzero spherical-line factor.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra LieModule MeasureTheory
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRootFiniteDimensional
open scoped Classical

local instance originalFullIntegralRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
private theorem exists_original_simple_root_kernel_lie_intertwiner_of_covariance
    {EG EB EK G A D : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B K M : Subgroup G) [Finite M] [CompactSpace K] (hM : M = B ⊓ K)
    (hsq : ∀ x : M, x ^ 2 = 1)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EG) ∞ (B.subtype : B → G))
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (K.subtype : K → G))
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (R : G →* Dˣ) (hR : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, D) ∞ R)
    (hRi : Function.Injective R)
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (ϑ : GroupLieAlgebra 𝓘(ℝ, EG) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (ha : ∀ X : a, ϑ (X : GroupLieAlgebra 𝓘(ℝ, EG) G) =
      -(X : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (hφ : ∀ β, φ β ≠ 0) (hH : ∀ β, φ β sl2H ∈ a)
    (hE : ∀ β, φ β sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, EG) G) (β.1 : a → ℝ))
    (hτ : ∀ β X, φ β (sl2NegativeTranspose X) = ϑ (φ β X))
    (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      B.subtype).toLinearMap.range = a.toSubmodule ⊔
        (⨆ β : {β : a.root // 0 < β.1 H₀},
          (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
    (hsum : Function.Surjective
      ((mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1).coprod
        (mfderiv 𝓘(ℝ, EK) 𝓘(ℝ, EG) K.subtype 1)))
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (c₀ : a ≃ₗ[ℝ] A)
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) B)
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y =
        c₀ ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Y, hY⟩)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (α : a.root)
    (hSimple : IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H₀} α)
    (r : ℝ → K)
    (hr : IsNormalizedRootRotation (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK))
      K.subtype (φ α) r)
    (Φ : RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) Φ 1 X = φ α (sl2TangentLieEquiv X))
    (ν : A →ₗ[ℝ] ℂ) (s : ℂ) (kernel : ℝ → ℂ)
    (hKernel :
      let C := B.comap K.subtype
      let U := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, EK)
        (MonoidHom.id K) C.subtype (Representation.trivial ℂ C ℂ)
      ∃ T : Representation.IntertwiningMap U.toRepresentation U.toRepresentation,
        (∀ (f : U.toSubmodule) (u : K), (T f).val.val u =
          ∫ t in (0 : ℝ)..Real.pi, kernel t * f.val.val (r t * u)) ∧
        (∫ t in (0 : ℝ)..Real.pi, kernel t) ≠ 0)
    (hCartan : ∀ (F F' : ℝ → ℂ), (∀ t, HasDerivAt F (F' t) t) → Continuous F' →
      (∫ t in (0 : ℝ)..Real.pi, kernel t * ((s + 1) * (Real.cos (2 * t) : ℂ) * F t +
        (Real.sin (2 * t) : ℂ) * F' t)) = -(s - 1) * ∫ t in (0 : ℝ)..Real.pi, kernel t * F t)
    (hUpper : ∀ (F F' : ℝ → ℂ), (∀ t, HasDerivAt F (F' t) t) → Continuous F' →
      (∫ t in (0 : ℝ)..Real.pi, kernel t * (((s + 1) / 2) * (Real.sin (2 * t) : ℂ) * F t +
        (Real.sin t : ℂ) ^ 2 * F' t)) = 0)
    (hν : ν (c₀ ⟨φ α sl2H, hH α⟩) = s) :
    let roots := (Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀)).image
      (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
    let Hα := c₀ ⟨φ α sl2H, hH α⟩
    let αA := (α.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap
    let η := ν - ν Hα • (Algebra.linearMap ℝ ℂ).comp αA
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    let Q := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots η
    let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    let dQ := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots η
    ∃ T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val (u : G) =
        ∫ t in (0 : ℝ)..Real.pi, kernel t *
          f.val.val ((r t * u : K) : G)) ∧
      (∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) G) (f : P.toSubmodule),
        T (dP X f) = dQ X (T f)) ∧
      (∀ (v : Representation.invariants (V := P.toSubmodule) P.toRepresentation) (w : Representation.invariants (V := Q.toSubmodule) Q.toRepresentation),
        v.val.val.val (1 : G) = 1 → w.val.val.val (1 : G) = 1 →
          T (v : P.toSubmodule) =
            (∫ t in (0 : ℝ)..Real.pi, kernel t) • (w : Q.toSubmodule)) ∧
      (∫ t in (0 : ℝ)..Real.pi, kernel t) ≠ 0 ∧
      ∃ htwo : αA Hα = 2, η = ν.comp (Module.reflection htwo).toLinearMap := by
  classical
  let I := 𝓘(ℝ, EG)
  let IB := 𝓘(ℝ, EB)
  let IK := 𝓘(ℝ, EK)
  let : CompleteSpace EB := FiniteDimensional.complete ℝ EB
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  dsimp only
  let roots := (Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀)).image
    (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
  let ρ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ β ∈ roots, β)
  let Hαa : a := ⟨φ α sl2H, hH α⟩
  let Hα := c₀ Hαa
  let αA := (α.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap
  let αC := (Algebra.linearMap ℝ ℂ).comp αA
  let η := ν - ν Hα • αC
  let P := normalizedPrincipalSeries I B K m logA (Representation.trivial ℂ M ℂ) roots ν
  let Q := normalizedPrincipalSeries I B K m logA (Representation.trivial ℂ M ℂ) roots η
  let dP := normalizedPrincipalSeriesLieAction I B K m logA
    (Representation.trivial ℂ M ℂ) roots ν
  let dQ := normalizedPrincipalSeriesLieAction I B K m logA
    (Representation.trivial ℂ M ℂ) roots η
  let j := LieGroups.homLieHom (I := IB) (J := I) B.subtype hB
  let N : Submodule ℝ (GroupLieAlgebra I G) :=
    ⨆ β : {β : a.root // 0 < β.1 H₀}, (rootSpace a (β.1.1 : a → ℝ)).toSubmodule
  let S : Submodule ℝ (GroupLieAlgebra I G) :=
    ⨆ β : {β : a.root // 0 < β.1 H₀ ∧ β ≠ α},
      (rootSpace a (β.1.1 : a → ℝ)).toSubmodule
  have hja : j.toLinearMap.range = a.toSubmodule ⊔ N := hBimage
  have hSa : S ≤ N := iSup_le fun β ↦
    le_iSup_of_le (⟨β.1, β.property.1⟩ : {β : a.root // 0 < β.1 H₀}) le_rfl
  have haB : a.toSubmodule ≤ j.toLinearMap.range := by rw [hja]; exact le_sup_left
  have hNB : N ≤ j.toLinearMap.range := by rw [hja]; exact le_sup_right
  have hEroot : φ α sl2E ∈ rootSpace a (α.1 : a → ℝ) :=
    weightSpace_le_genWeightSpace _ _ (hE α)
  have hEN : φ α sl2E ∈ N := by
    have hrootN : (rootSpace a (α.1 : a → ℝ)).toSubmodule ≤ N :=
      le_iSup_of_le (⟨α, hSimple.1⟩ : {β : a.root // 0 < β.1 H₀}) le_rfl
    exact hrootN hEroot
  let YH : GroupLieAlgebra IB B := Classical.choose (haB (hH α))
  have hYH : mfderiv IB I B.subtype 1 YH = φ α sl2H :=
    Classical.choose_spec (haB (hH α))
  let YE : GroupLieAlgebra IB B := Classical.choose (hNB hEN)
  have hYE : mfderiv IB I B.subtype 1 YE = φ α sl2E :=
    Classical.choose_spec (hNB hEN)
  have hlogH : mfderiv IB 𝓘(ℝ, A) (fun y : B ↦ (logA y).toAdd) 1 YH = Hα := by
    have hmem : mfderiv IB I B.subtype 1 YH ∈ a := hYH.symm ▸ hH α
    have h := hlogCartan YH hmem
    have hcartan : (⟨mfderiv IB I B.subtype 1 YH, hmem⟩ : a) = Hαa :=
      Subtype.ext hYH
    exact h.trans (congrArg c₀ hcartan)
  have hcoordinates := original_simple_root_normalized_parameter_coordinates
    a ϑ ha φ hφ hH hE hτ H₀ hreg c₀ α hSimple
  have htwo : αA Hα = 2 := Classical.choose hcoordinates
  have hρ := (Classical.choose_spec hcoordinates).1
  have hreflect := (Classical.choose_spec hcoordinates).2.1
  have hαH : α.1 Hαa = 2 := original_normalized_root_cartan_pairing_two
    a ϑ ha α (φ α) (hφ α) (hH α) (hE α) (hτ α)
  have hsource : (ν + ρ)
      (mfderiv IB 𝓘(ℝ, A) (fun y : B ↦ (logA y).toAdd) 1 YH) =
      (s + 1) := by
    rw [hlogH, LinearMap.add_apply, hν, hρ]
  have htarget : (η + ρ) Hα = -(s - 1) := by
    change (ν Hα - ν Hα * (αA Hα : ℂ)) + ρ Hα = _
    rw [htwo, hν, hρ, Complex.ofReal_ofNat]
    ring
  have hcompact := exists_original_principalSeries_compact_kernel_of_convolution
    B K M hM hsq m logA hm hlog b k hBK hb hk roots r kernel hKernel ν η
  let T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation :=
    Classical.choose hcompact
  have hTpoint := (Classical.choose_spec hcompact).1
  have hTspherical := (Classical.choose_spec hcompact).2.1
  have hmass := (Classical.choose_spec hcompact).2.2
  have hTidentity (f : P.toSubmodule) : (T f).val.val (1 : G) =
      ∫ t in (0 : ℝ)..Real.pi, kernel t * f.val.val (r t : G) := by
    simpa only [mul_one, Subgroup.coe_one] using hTpoint f (1 : K)
  refine ⟨T, hTpoint, ?_, hTspherical, hmass, htwo, (hreflect ν).symm⟩
  apply differentiatedInduction_intertwining_of_borel_identity_evaluation
    I B K IB IK hK (fun g ↦ ⟨b g, k g, hBK g⟩) hsum
      (normalizedInducingRepresentation m logA (Representation.trivial ℂ M ℂ) roots ν)
      (normalizedInducingRepresentation m logA (Representation.trivial ℂ M ℂ) roots η) T
  intro Y f
  let ev : Q.toSubmodule →ₗ[ℂ] ℂ := {
    toFun := fun v ↦ v.val.val (1 : G)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  let evT : P.toSubmodule →ₗ[ℂ] ℂ := ev.comp T.toLinearMap
  let l : GroupLieAlgebra I G →ₗ[ℝ] ℂ := {
    toFun := fun X ↦ evT (dP (1 ⊗ₜ[ℝ] X) f) - ev (dQ (1 ⊗ₜ[ℝ] X) (T f))
    map_add' := fun X Z ↦ by
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply]
      ring
    map_smul' := fun c X ↦ by
      have ht : (1 : ℂ) ⊗ₜ[ℝ] (c • X) =
          (c : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Complex.real_smul,
          smul_eq_mul, mul_one]
      rw [ht]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      change (c : ℂ) * evT (dP (1 ⊗ₜ[ℝ] X) f) -
          (c : ℂ) * ev (dQ (1 ⊗ₜ[ℝ] X) (T f)) =
        (c : ℂ) * (evT (dP (1 ⊗ₜ[ℝ] X) f) - ev (dQ (1 ⊗ₜ[ℝ] X) (T f)))
      ring }
  have hzeroH : l (φ α sl2H) = 0 := by
    have hs := (original_principalSeries_rankOneKernel_cartan_and_upper_of_covariance I B K IB IK
      hB hK R hR hRi m logA hlog roots ν (φ α) r hr Φ hΦ hdΦ YH YE hYH hYE s kernel hCartan hUpper hsource f).1
    have ht := original_normalizedPrincipalSeries_borel_identity_value I B K IB hB
      m logA hlog roots η (T f) YH
    rw [hYH, hlogH, htarget] at ht
    change (T (dP (1 ⊗ₜ[ℝ] φ α sl2H) f)).val.val (1 : G) -
      (dQ (1 ⊗ₜ[ℝ] φ α sl2H) (T f)).val.val (1 : G) = 0
    rw [hTidentity, hs, ht, hTidentity, sub_self]
  have hzeroE : l (φ α sl2E) = 0 := by
    have hs := (original_principalSeries_rankOneKernel_cartan_and_upper_of_covariance I B K IB IK
      hB hK R hR hRi m logA hlog roots ν (φ α) r hr Φ hΦ hdΦ YH YE hYH hYE s kernel hCartan hUpper hsource f).2
    have ht := original_normalizedPrincipalSeries_positiveRootSum_identity_zero I B K IB hB
      R hR hRi a H₀ hreg hBimage m logA hlog roots η (T f) (φ α sl2E) hEN
    change (T (dP (1 ⊗ₜ[ℝ] φ α sl2E) f)).val.val (1 : G) -
      (dQ (1 ⊗ₜ[ℝ] φ α sl2E) (T f)).val.val (1 : G) = 0
    rw [hTidentity, hs, ht, sub_self]
  have hzeroS (X : GroupLieAlgebra I G) (hX : X ∈ S) : l X = 0 := by
    have hs := original_principalSeries_weightedKernel_other_positive_eq_zero I B K IB IK
      hB hK R hR hRi a ϑ ha φ hφ hH hE hτ H₀ hreg hBimage m logA hlog
        roots ν α hSimple r hr kernel X hX f
    have ht := original_normalizedPrincipalSeries_positiveRootSum_identity_zero I B K IB hB
      R hR hRi a H₀ hreg hBimage m logA hlog roots η (T f) X (hSa hX)
    change (T (dP (1 ⊗ₜ[ℝ] X) f)).val.val (1 : G) -
      (dQ (1 ⊗ₜ[ℝ] X) (T f)).val.val (1 : G) = 0
    rw [hTidentity, hs, ht, sub_self]
  have hzeroKer (X : a) (hX : α.1 X = 0) : l (X : GroupLieAlgebra I G) = 0 := by
    let YB : GroupLieAlgebra IB B := Classical.choose (haB X.property)
    have hYB : mfderiv IB I B.subtype 1 YB = (X : GroupLieAlgebra I G) :=
      Classical.choose_spec (haB X.property)
    have hYmem : mfderiv IB I B.subtype 1 YB ∈ a := hYB.symm ▸ X.property
    have hlogX : mfderiv IB 𝓘(ℝ, A) (fun y : B ↦ (logA y).toAdd) 1 YB = c₀ X := by
      have h := hlogCartan YB hYmem
      have hcartan : (⟨mfderiv IB I B.subtype 1 YB, hYmem⟩ : a) = X :=
        Subtype.ext hYB
      exact h.trans (congrArg c₀ hcartan)
    have hηX : (η + ρ) (c₀ X) = (ν + ρ) (c₀ X) := by
      change (ν (c₀ X) - ν Hα * (α.1 (c₀.symm (c₀ X)) : ℂ)) + ρ (c₀ X) = _
      rw [c₀.symm_apply_apply, hX]
      simp only [Complex.ofReal_zero, mul_zero, sub_zero, LinearMap.add_apply]
    have hformula (t : ℝ) : (dP (1 ⊗ₜ[ℝ] (X : GroupLieAlgebra I G)) f).val.val (r t : G) = (ν + ρ) (c₀ X) * f.val.val (r t : G) := by
      let f' : (smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype
          (normalizedInducingRepresentation m logA
            (Representation.trivial ℂ M ℂ) roots ν)).toSubmodule := f
      have heval := differentiatedInducedAction_tmul_apply
        (I := I) K.subtype B.subtype
        (normalizedInducingRepresentation m logA (Representation.trivial ℂ M ℂ) roots ν)
        1 (X : GroupLieAlgebra I G) f' (r t : G)
      change (dP (1 ⊗ₜ[ℝ] (X : GroupLieAlgebra I G)) f).val.val (r t : G) =
        (1 : ℂ) • rightTranslationDerivative I (X : GroupLieAlgebra I G)
          f.val.val (r t : G) at heval
      rw [one_smul] at heval
      have hadjoint := rightTranslationDerivative_eq_left_differential_adjoint I
        f.val.val f.property.1 (X : GroupLieAlgebra I G) (r t : G)
      rw [original_rootRotation_fixes_cartan_root_kernel I K IK hK R hR hRi a
        ϑ ha (α.1 : a →ₗ[ℝ] ℝ) (φ α) (hE α) (hτ α) r hr X hX t] at hadjoint
      have h := original_normalizedInducing_left_differential I B K IB hB
        m logA hlog roots ν f YB (r t : G)
      rw [hYB, hlogX] at h
      exact heval.trans (hadjoint.trans h)
    have ht := original_normalizedPrincipalSeries_borel_identity_value I B K IB hB
      m logA hlog roots η (T f) YB
    rw [hYB, hlogX, hηX] at ht
    change (T (dP (1 ⊗ₜ[ℝ] (X : GroupLieAlgebra I G)) f)).val.val (1 : G) -
      (dQ (1 ⊗ₜ[ℝ] (X : GroupLieAlgebra I G)) (T f)).val.val (1 : G) = 0
    rw [hTidentity, ht, hTidentity]
    simp_rw [hformula]
    have hfactor : (∫ t in (0 : ℝ)..Real.pi, kernel t *
        ((ν + ρ) (c₀ X) * f.val.val (r t : G))) =
      (ν + ρ) (c₀ X) * ∫ t in (0 : ℝ)..Real.pi,
        kernel t * f.val.val (r t : G) := by
      simp_rw [mul_left_comm _ ((ν + ρ) (c₀ X))]
      exact intervalIntegral.integral_const_mul _ _
    rw [hfactor, sub_self]
  have hzeroCartan (X : a) : l (X : GroupLieAlgebra I G) = 0 := by
    let X₀ : a := X - (α.1 X / 2) • Hαa
    have hX₀ : α.1 X₀ = 0 := by
      change (α.1 : a →ₗ[ℝ] ℝ)
        (X - ((α.1 : a →ₗ[ℝ] ℝ) X / 2) • Hαa) = 0
      have hαHL : (α.1 : a →ₗ[ℝ] ℝ) Hαa = 2 := hαH
      rw [map_sub, map_smul, hαHL, smul_eq_mul]
      ring
    have h := hzeroKer X₀ hX₀
    change l ((X : GroupLieAlgebra I G) - (α.1 X / 2) • φ α sl2H) = 0 at h
    rw [map_sub, map_smul, hzeroH, smul_zero, sub_zero] at h
    exact h
  have hBker : j.toLinearMap.range ≤ l.ker := by
    rw [hja]
    apply sup_le
    · intro X hX
      exact hzeroCartan ⟨X, hX⟩
    · refine iSup_le fun β ↦ ?_
      intro X hX
      change l X = 0
      by_cases hβα : β.1 = α
      · have hXα : X ∈ rootSpace a (α.1 : a → ℝ) := by
          have hXroot : X ∈ rootSpace a (β.1.1 : a → ℝ) := hX
          simpa only [hβα] using hXroot
        have hdim := (finrank_rootSpace_and_le_derivedSeries_of_hasCentralRadical a
          (α.1 : a → ℝ) (a.isNonZero_coe_root α) α.1.genWeightSpace_ne_bot).1
        let e : rootSpace a (α.1 : a → ℝ) := ⟨φ α sl2E, hEroot⟩
        have he : e ≠ 0 := by
          intro h
          exact sl2Hom_upper_ne_zero_of_ne_zero (φ α) (hφ α) (congrArg Subtype.val h)
        have hscalar := (finrank_eq_one_iff_of_nonzero' e he).mp hdim ⟨X, hXα⟩
        let c : ℝ := Classical.choose hscalar
        have hc : c • e = ⟨X, hXα⟩ := Classical.choose_spec hscalar
        have hcx : c • φ α sl2E = X := congrArg Subtype.val hc
        rw [← hcx, map_smul, hzeroE, smul_zero]
      · have hrootS : (rootSpace a (β.1.1 : a → ℝ)).toSubmodule ≤ S :=
          le_iSup_of_le
            (⟨β.1, β.property, hβα⟩ : {β : a.root // 0 < β.1 H₀ ∧ β ≠ α}) le_rfl
        exact hzeroS X (hrootS hX)
  have hz : l (j Y) = 0 := hBker ⟨Y, rfl⟩
  exact sub_eq_zero.mp hz

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3900000 in
/-- The actual original simple-root integral at each positive odd
coroot parameter intertwines the full original complex Lie actions.
The actual original reflected parameter and nonzero spherical factor
are retained; no Lie intertwining or coefficient equality is assumed.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_simple_root_integral_lie_intertwiner
    {EG EB EK G A D : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B K M : Subgroup G) [Finite M] [CompactSpace K] (hM : M = B ⊓ K)
    (hsq : ∀ x : M, x ^ 2 = 1)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EG) ∞ (B.subtype : B → G))
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (K.subtype : K → G))
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (R : G →* Dˣ) (hR : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, D) ∞ R)
    (hRi : Function.Injective R)
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (ϑ : GroupLieAlgebra 𝓘(ℝ, EG) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (ha : ∀ X : a, ϑ (X : GroupLieAlgebra 𝓘(ℝ, EG) G) =
      -(X : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (hφ : ∀ β, φ β ≠ 0) (hH : ∀ β, φ β sl2H ∈ a)
    (hE : ∀ β, φ β sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, EG) G) (β.1 : a → ℝ))
    (hτ : ∀ β X, φ β (sl2NegativeTranspose X) = ϑ (φ β X))
    (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      B.subtype).toLinearMap.range = a.toSubmodule ⊔
        (⨆ β : {β : a.root // 0 < β.1 H₀},
          (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
    (hsum : Function.Surjective
      ((mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1).coprod
        (mfderiv 𝓘(ℝ, EK) 𝓘(ℝ, EG) K.subtype 1)))
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (c₀ : a ≃ₗ[ℝ] A)
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) B)
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y =
        c₀ ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Y, hY⟩)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (α : a.root)
    (hSimple : IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H₀} α)
    (r : ℝ → K)
    (hr : IsNormalizedRootRotation (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK))
      K.subtype (φ α) r)
    (hpi : r Real.pi ∈ B.comap K.subtype)
    (hconj : ∀ x : B.comap K.subtype,
      (∀ t : ℝ, r t * (x : K) = (x : K) * r t) ∨
      (∀ t : ℝ, r t * (x : K) = (x : K) * r (-t)))
    (Φ : RealCoveringGroup.RealSL 2 →* G)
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
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    let Q := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots η
    let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    let dQ := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots η
    ∃ T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val (u : G) =
        ∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
          f.val.val ((r t * u : K) : G)) ∧
      (∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) G) (f : P.toSubmodule),
        T (dP X f) = dQ X (T f)) ∧
      (∀ (v : Representation.invariants (V := P.toSubmodule) P.toRepresentation) (w : Representation.invariants (V := Q.toSubmodule) Q.toRepresentation),
        v.val.val.val (1 : G) = 1 → w.val.val.val (1 : G) = 1 →
          T (v : P.toSubmodule) =
            (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n)) • (w : Q.toSubmodule)) ∧
      (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n)) ≠ 0 ∧
      ∃ htwo : αA Hα = 2, η = ν.comp (Module.reflection htwo).toLinearMap := by
  let s : ℂ := ((2 * n + 1 : ℕ) : ℂ)
  have hs₁ : s + 1 = ((2 * n + 2 : ℕ) : ℂ) := by dsimp [s]; push_cast; ring
  have hs₂ : (s + 1) / 2 = ((n + 1 : ℕ) : ℂ) := by dsimp [s]; push_cast; ring
  have hs₀ : s - 1 = ((2 * n : ℕ) : ℂ) := by dsimp [s]; push_cast; ring
  obtain ⟨T, hT, _, hmass⟩ := exists_compact_evenSineKernel_intertwiner
    𝓘(ℝ, EK) (B.comap K.subtype) r hr.1.continuous hr.2.2.1 hpi hconj n
  exact exists_original_simple_root_kernel_lie_intertwiner_of_covariance
    B K M hM hsq hB hK R hR hRi a ϑ ha φ hφ hH hE hτ H₀ hreg hBimage hsum
    m logA hm hlog c₀ hlogCartan b k hBK hb hk α hSimple r hr Φ hΦ hdΦ
    ν s (fun t ↦ (Real.sin t : ℂ) ^ (2 * n)) ⟨T, hT, hmass⟩
    (fun F F' hF hF' ↦ by simpa only [hs₁, hs₀] using evenSineKernel_cartan_integral n F F' hF hF')
    (fun F F' hF hF' ↦ by simpa only [hs₂] using evenSineKernel_root_integral n F F' hF hF') hν

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3900000 in
/-- The positive real simple-root integral intertwines the full complexified
Lie actions on the actual original scalar principal series.

Blueprint: unitary_shimura.type_a_real_simple_root_lie_intertwiner
-/
theorem exists_original_simple_root_real_integral_lie_intertwiner
    {EG EB EK G A D : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B K M : Subgroup G) [Finite M] [CompactSpace K] (hM : M = B ⊓ K)
    (hsq : ∀ x : M, x ^ 2 = 1)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EG) ∞ (B.subtype : B → G))
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (K.subtype : K → G))
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (R : G →* Dˣ) (hR : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, D) ∞ R)
    (hRi : Function.Injective R)
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (ϑ : GroupLieAlgebra 𝓘(ℝ, EG) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (ha : ∀ X : a, ϑ (X : GroupLieAlgebra 𝓘(ℝ, EG) G) =
      -(X : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (hφ : ∀ β, φ β ≠ 0) (hH : ∀ β, φ β sl2H ∈ a)
    (hE : ∀ β, φ β sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, EG) G) (β.1 : a → ℝ))
    (hτ : ∀ β X, φ β (sl2NegativeTranspose X) = ϑ (φ β X))
    (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      B.subtype).toLinearMap.range = a.toSubmodule ⊔
        (⨆ β : {β : a.root // 0 < β.1 H₀},
          (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
    (hsum : Function.Surjective
      ((mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1).coprod
        (mfderiv 𝓘(ℝ, EK) 𝓘(ℝ, EG) K.subtype 1)))
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (c₀ : a ≃ₗ[ℝ] A)
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) B)
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y =
        c₀ ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Y, hY⟩)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (α : a.root)
    (hSimple : IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H₀} α)
    (r : ℝ → K)
    (hr : IsNormalizedRootRotation (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK))
      K.subtype (φ α) r)
    (hpi : r Real.pi ∈ B.comap K.subtype)
    (hconj : ∀ x : B.comap K.subtype,
      (∀ t : ℝ, r t * (x : K) = (x : K) * r t) ∨
      (∀ t : ℝ, r t * (x : K) = (x : K) * r (-t)))
    (Φ : RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) Φ 1 X = φ α (sl2TangentLieEquiv X))
    (ν : A →ₗ[ℝ] ℂ) {s : ℝ} (hs : 0 < s)
    (hν : ν (c₀ ⟨φ α sl2H, hH α⟩) = (s : ℂ)) :
    let roots := (Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀)).image
      (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
    let Hα := c₀ ⟨φ α sl2H, hH α⟩
    let αA := (α.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap
    let η := ν - ν Hα • (Algebra.linearMap ℝ ℂ).comp αA
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    let Q := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots η
    let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    let dQ := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots η
    ∃ T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val (u : G) =
        ∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) *
          f.val.val ((r t * u : K) : G)) ∧
      (∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) G) (f : P.toSubmodule),
        T (dP X f) = dQ X (T f)) ∧
      (∀ (v : Representation.invariants (V := P.toSubmodule) P.toRepresentation) (w : Representation.invariants (V := Q.toSubmodule) Q.toRepresentation),
        v.val.val.val (1 : G) = 1 → w.val.val.val (1 : G) = 1 →
          T (v : P.toSubmodule) =
            (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ)) • (w : Q.toSubmodule)) ∧
      (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ)) ≠ 0 ∧
      ∃ htwo : αA Hα = 2, η = ν.comp (Module.reflection htwo).toLinearMap := by
  have hs₁ : (s : ℂ) + 1 = ((s + 1 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_add, Complex.ofReal_one]
  have hs₀ : (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_one]
  have hs₂ : ((s : ℂ) + 1) / 2 = (((s + 1) / 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat]
  obtain ⟨T, hT, _, hmass⟩ := exists_compact_realSineKernel_intertwiner
    𝓘(ℝ, EK) (B.comap K.subtype) r hr.1.continuous hr.2.2.1 hpi hconj hs
  exact exists_original_simple_root_kernel_lie_intertwiner_of_covariance
    B K M hM hsq hB hK R hR hRi a ϑ ha φ hφ hH hE hτ H₀ hreg hBimage hsum
    m logA hm hlog c₀ hlogCartan b k hBK hb hk α hSimple r hr Φ hΦ hdΦ
    ν (s : ℂ) (fun t ↦ ((Real.sin t ^ (s - 1) : ℝ) : ℂ)) ⟨T, hT, hmass⟩
    (fun F F' hF hF' ↦ by simpa only [hs₁, hs₀] using realSineKernel_cartan_integral hs F F' hF hF')
    (fun F F' hF hF' ↦ by simpa only [hs₂] using realSineKernel_root_integral hs F F' hF hF') hν

end Langlands.RealCoveringGroups

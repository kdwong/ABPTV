import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRotationDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactConvolutionFiniteVectors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EvenSineKernelReflection
import Mathlib.Tactic

/-!
# The original compact rank-one integral on the same inducing carrier

The actual rotation addition, endpoint and signed conjugation identities
give the original inducing-intersection invariance. The integral is then
an actual compact intertwining linear map on the existing smooth
compact-finite coinduced space, nonzero on its constant spherical line.
Complex Lie intertwining is a further assertion, not a conclusion of
compact equivariance.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- Signed actual rotation conjugation proves original left invariance,
and hence constructs the actual compact kernel operator on the same
original smooth compact-finite inducing carrier.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_compact_evenSineKernel_intertwiner
    {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
    (C : Subgroup K) (r : ℝ → K) (hr : Continuous r)
    (hadd : ∀ s t, r (s + t) = r s * r t) (hpi : r Real.pi ∈ C)
    (hconj : ∀ m : C,
      (∀ t : ℝ, r t * (m : K) = (m : K) * r t) ∨
      (∀ t : ℝ, r t * (m : K) = (m : K) * r (-t))) (n : ℕ) :
    let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K)
      C.subtype (Representation.trivial ℂ C ℂ)
    ∃ T : Representation.IntertwiningMap P.toRepresentation P.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val u =
        ∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
          f.val.val (r t * u)) ∧
      (∀ (v : P.toSubmodule), (∀ u : K, v.val.val u = 1) →
        T v = (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n)) • v) ∧
      (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n)) ≠ 0 := by
  classical
  dsimp only
  let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K)
    C.subtype (Representation.trivial ℂ C ℂ)
  have hleft (f : P.toSubmodule) (m : C) (u : K) :
      (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
        f.val.val (r t * ((m : K) * u))) =
      ∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
        f.val.val (r t * u) := by
    have hf (c : C) (x : K) : f.val.val ((c : K) * x) = f.val.val x :=
      f.val.property c x
    rcases hconj m with hplus | hminus
    · apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [← mul_assoc, hplus t, mul_assoc, hf]
    · have hperiod : Function.Periodic (fun t : ℝ ↦ f.val.val (r t * u)) Real.pi := by
        intro t
        dsimp only
        rw [add_comm t Real.pi, hadd, mul_assoc]
        exact hf ⟨r Real.pi, hpi⟩ (r t * u)
      calc
        (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
            f.val.val (r t * ((m : K) * u))) =
          ∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
            f.val.val (r (-t) * u) := by
              apply intervalIntegral.integral_congr
              intro t _
              dsimp only
              rw [← mul_assoc, hminus t, mul_assoc, hf]
        _ = _ := evenSineKernel_integral_neg_of_periodic n _ hperiod
  have hw : Continuous (fun t : ℝ ↦ (Real.sin t : ℂ) ^ (2 * n)) :=
    (Complex.continuous_ofReal.comp Real.continuous_sin).pow _
  obtain ⟨T, hT⟩ := exists_smooth_kFinite_compact_convolution I C C r hr
    (fun t : ℝ ↦ (Real.sin t : ℂ) ^ (2 * n)) hw 0 Real.pi hleft
  refine ⟨T, hT, ?_, evenSineKernel_complex_mass_ne_zero n⟩
  intro v hv
  apply Subtype.ext
  apply Subtype.ext
  funext u
  rw [hT]
  change (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
    v.val.val (r t * u)) =
      (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n)) * v.val.val u
  simp only [hv, mul_one]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The simple-root compact integral with the quarter-rotation
identification preserves the actual inducing type. This applies to
genuine inducing types and retains their original value space.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem exists_reflected_compact_evenSineKernel_intertwiner
    {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [Module.Finite ℂ V] [CompleteSpace V]
    (C : Subgroup K) (r : ℝ → K) (hr : Continuous r) (hzero : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t) (hpi : r Real.pi ∈ C)
    (hconj : ∀ m : C,
      (∀ t : ℝ, r t * (m : K) = (m : K) * r t) ∨
      (∀ t : ℝ, r t * (m : K) = (m : K) * r (-t)))
    (δ : Representation ℂ C V) (μ : Representation ℂ K V)
    (hres : μ.comp C.subtype = δ) (n : ℕ) :
    let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K) C.subtype δ
    ∃ T : Representation.IntertwiningMap P.toRepresentation P.toRepresentation,
      ∀ (f : P.toSubmodule) (u : K),
        (T f).val.val u = μ (r (-(Real.pi / 2)))
          (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) • f.val.val (r t * u)) := by
  classical
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
  let : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K) C.subtype δ
  let A := μ (r (-(Real.pi / 2)))
  let w (t : ℝ) : ℂ := (Real.sin t : ℂ) ^ (2 * n)
  have hw : Continuous w := (Complex.continuous_ofReal.comp Real.continuous_sin).pow _
  have hδ (m : C) : δ m = μ (m : K) := (DFunLike.congr_fun hres m).symm
  have hrπ : r (-Real.pi) = (r Real.pi)⁻¹ := by
    calc
      r (-Real.pi) = (r (-Real.pi) * r Real.pi) * (r Real.pi)⁻¹ := by simp [mul_assoc]
      _ = (r Real.pi)⁻¹ := by rw [← hadd, neg_add_cancel, hzero, one_mul]
  let mπ : C := ⟨r (-Real.pi), hrπ.symm ▸ C.inv_mem hpi⟩
  have hmap (L : V →ₗ[ℂ] V) (F : ℝ → V) (hF : Continuous F) :
      (∫ t in (0 : ℝ)..Real.pi, L (F t)) = L (∫ t in (0 : ℝ)..Real.pi, F t) :=
    ((L.restrictScalars ℝ).toContinuousLinearMap).intervalIntegral_comp_comm
      (hF.intervalIntegrable 0 Real.pi)
  have hleft (f : P.toSubmodule) (m : C) (u : K) :
      A (∫ t in (0 : ℝ)..Real.pi, w t • f.val.val (r t * ((m : K) * u))) =
        δ m (A (∫ t in (0 : ℝ)..Real.pi, w t • f.val.val (r t * u))) := by
    have hf (c : C) (x : K) : f.val.val ((c : K) * x) = δ c (f.val.val x) :=
      f.val.property c x
    let F (t : ℝ) := w t • f.val.val (r t * u)
    have hF : Continuous F := hw.smul (f.property.1.continuous.comp (hr.mul continuous_const))
    rcases hconj m with hplus | hminus
    · have he : (∫ t in (0 : ℝ)..Real.pi, w t • f.val.val (r t * ((m : K) * u))) =
          δ m (∫ t in (0 : ℝ)..Real.pi, F t) := by
        rw [← hmap (δ m) F hF]
        apply intervalIntegral.integral_congr
        intro t _
        dsimp only [F]
        rw [← mul_assoc, hplus, mul_assoc, hf, map_smul]
      rw [he, hδ]
      change μ (r (-(Real.pi / 2))) (μ (m : K) _) = μ (m : K) (μ (r (-(Real.pi / 2))) _)
      simp only [F, ← Module.End.mul_apply, ← map_mul, hplus]
    · let L := δ m * δ mπ
      have he₀ : (∫ t in (0 : ℝ)..Real.pi, w t • f.val.val (r t * ((m : K) * u))) =
          ∫ t in (0 : ℝ)..Real.pi, L (F (Real.pi - t)) := by
        apply intervalIntegral.integral_congr
        intro t _
        have hrt : r (-t) = r (-Real.pi) * r (Real.pi - t) := by
          rw [← hadd, show -Real.pi + (Real.pi - t) = -t by ring]
        have hft : f.val.val (r t * ((m : K) * u)) =
            δ m (δ mπ (f.val.val (r (Real.pi - t) * u))) := by
          rw [← mul_assoc, hminus, mul_assoc, hf, hrt, mul_assoc]
          exact congrArg (δ m) (hf mπ _)
        dsimp only
        rw [hft]
        simp only [F, L, w, Real.sin_pi_sub, map_smul, Module.End.mul_apply]
      rw [he₀]
      have hs := intervalIntegral.integral_comp_sub_left (fun t ↦ L (F t)) Real.pi
        (a := (0 : ℝ)) (b := Real.pi)
      rw [sub_self, sub_zero] at hs
      rw [hs, hmap L F hF]
      change A ((δ m * δ mπ) _) = δ m (A _)
      rw [hδ m, hδ mπ]
      simp only [A, ← Module.End.mul_apply, ← map_mul]
      have hm : r (-(Real.pi / 2)) * ((m : K) * r (-Real.pi)) =
          (m : K) * r (-(Real.pi / 2)) := by
        rw [← mul_assoc, hminus, mul_assoc, ← hadd]
        congr 2
        ring
      rw [hm]
  exact exists_smooth_kFinite_compact_weightedConvolution I C C δ δ r hr w hw 0 Real.pi A hleft

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- On a compact type whose rotation has weights in ${kappa,-kappa}$
with $|kappa|<1$, the quarter-rotation-normalized sine-kernel integral is
a nonzero scalar on the original representation space.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem exists_nonzero_evenSineKernel_scalar_on_rotation_weights
    {K V : Type*} [Group K]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [Module.Finite ℂ V] [CompleteSpace V]
    (r : ℝ → K) (hadd : ∀ s t, r (s + t) = r s * r t)
    (μ : Representation ℂ K V) (κ : ℝ) (hκ : |κ| < 1)
    (hweights : ∀ v : V, ∃ v₁ v₂ : V, v = v₁ + v₂ ∧
      (∀ t : ℝ, μ (r t) v₁ = Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • v₁) ∧
      ∀ t : ℝ, μ (r t) v₂ = Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • v₂)
    (n : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ v : V, μ (r (-(Real.pi / 2)))
      (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) • μ (r t) v) = c • v := by
  let : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  let w (t : ℝ) : ℂ := (Real.sin t : ℂ) ^ (2 * n)
  let W (a t : ℝ) : ℂ := w t * Complex.exp (((a * (t - Real.pi / 2) : ℝ) : ℂ) * Complex.I)
  let c := ∫ t in (0 : ℝ)..Real.pi, W κ t
  have hc : c ≠ 0 := by
    have h := (evenSineKernel_centeredWeight_integral n κ hκ).1
    have h' : 0 < c.re := by
      simpa only [c, W, w, Complex.ofReal_pow] using h
    intro he
    rw [he, Complex.zero_re] at h'
    exact (lt_irrefl (0 : ℝ)) h'
  have hcNeg : (∫ t in (0 : ℝ)..Real.pi, W (-κ) t) = c := by
    have he := intervalIntegral.integral_comp_sub_left (W κ) Real.pi
      (a := (0 : ℝ)) (b := Real.pi)
    rw [sub_self, sub_zero] at he
    have h (t : ℝ) : W κ (Real.pi - t) = W (-κ) t := by
      dsimp [W, w]
      rw [Real.sin_pi_sub]
      rw [show κ * (Real.pi - t - Real.pi / 2) = -κ * (t - Real.pi / 2) by ring]
    simpa only [h, c] using he
  let A := μ (r (-(Real.pi / 2)))
  have hcont (a : ℝ) (v : V)
      (hv : ∀ t : ℝ, μ (r t) v = Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) • v) :
      Continuous (fun t : ℝ ↦ w t • μ (r t) v) := by
    simp_rw [hv]
    dsimp only [w]
    fun_prop
  have hscalar (a : ℝ) (v : V)
      (hv : ∀ t : ℝ, μ (r t) v = Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) • v) :
      A (∫ t in (0 : ℝ)..Real.pi, w t • μ (r t) v) =
        (∫ t in (0 : ℝ)..Real.pi, W a t) • v := by
    have hi := (hcont a v hv).intervalIntegrable (μ := volume) 0 Real.pi
    have hA := ((A.restrictScalars ℝ).toContinuousLinearMap).intervalIntegral_comp_comm hi
    change (∫ t in (0 : ℝ)..Real.pi, A (w t • μ (r t) v)) =
      A (∫ t in (0 : ℝ)..Real.pi, w t • μ (r t) v) at hA
    rw [← hA, ← intervalIntegral.integral_smul_const]
    apply intervalIntegral.integral_congr
    intro t _
    change A (w t • μ (r t) v) = W a t • v
    rw [map_smul]
    have hrot : A (μ (r t) v) = μ (r (t - Real.pi / 2)) v := by
      dsimp only [A]
      rw [← Module.End.mul_apply, ← map_mul, ← hadd,
        show -(Real.pi / 2) + t = t - Real.pi / 2 by ring]
    rw [hrot, hv, smul_smul]
  refine ⟨c, hc, fun v ↦ ?_⟩
  obtain ⟨v₁, v₂, hv, h₁, h₂⟩ := hweights v
  change A (∫ t in (0 : ℝ)..Real.pi, w t • μ (r t) v) = c • v
  rw [hv]
  simp_rw [map_add, smul_add]
  rw [intervalIntegral.integral_add
    ((hcont κ v₁ h₁).intervalIntegrable 0 Real.pi)
    ((hcont (-κ) v₂ h₂).intervalIntegrable 0 Real.pi),
    map_add, hscalar κ v₁ h₁, hscalar (-κ) v₂ h₂, hcNeg]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- The original reflected compact integral is nonzero on the
pseudospherical compact type at every positive odd integral parameter.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem exists_reflected_compact_evenSineKernel_intertwiner_nonzero_on_pseudospherical_type
    {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [Module.Finite ℂ V] [CompleteSpace V]
    (C : Subgroup K) (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (hzero : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t) (hpi : r Real.pi ∈ C)
    (hconj : ∀ m : C,
      (∀ t : ℝ, r t * (m : K) = (m : K) * r t) ∨
      (∀ t : ℝ, r t * (m : K) = (m : K) * r (-t)))
    (δ : Representation ℂ C V) (μ : Representation ℂ K V)
    (hres : μ.comp C.subtype = δ)
    (hμ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ V) μ)
    (hperiod : r (4 * Real.pi) = 1)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance μ hμ
      (rootCompactGenerator (I := I) r hzero)).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (hTwo : r (2 * Real.pi) = 1 ∨ ∀ v : V, μ (r (2 * Real.pi)) v = -v) (n : ℕ) :
    let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K) C.subtype δ
    ∃ (T : Representation.IntertwiningMap P.toRepresentation P.toRepresentation) (c : ℂ),
      c ≠ 0 ∧
      (∀ (f : P.toSubmodule) (u : K),
        (T f).val.val u = μ (r (-(Real.pi / 2)))
          (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) • f.val.val (r t * u))) ∧
      ∀ (f : P.toSubmodule) (v : V), (∀ u : K, f.val.val u = μ u v) → T f = c • f := by
  let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K) C.subtype δ
  obtain ⟨T, hT⟩ := exists_reflected_compact_evenSineKernel_intertwiner I C r hr.continuous
    hzero hadd hpi hconj δ μ hres n
  have hκ : ∃ κ : ℝ, |κ| < 1 ∧
      ((κ = 0 ∧ r (2 * Real.pi) = 1) ∨
        (κ = 1 / 2 ∧ ∀ v : V, μ (r (2 * Real.pi)) v = -v)) := by
    rcases hTwo with he | he
    · exact ⟨0, by norm_num, Or.inl ⟨rfl, he⟩⟩
    · exact ⟨1 / 2, by norm_num, Or.inr ⟨rfl, he⟩⟩
  obtain ⟨κ, hκ, htype⟩ := hκ
  have hweights := exists_pseudospherical_rotation_weight_decomposition
    inferInstance μ hμ r hr hzero hadd hperiod hlevel κ htype
  obtain ⟨c, hc, hscalar⟩ := exists_nonzero_evenSineKernel_scalar_on_rotation_weights
    r hadd μ κ hκ hweights n
  refine ⟨T, c, hc, hT, fun f v hf ↦ ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext u
  change (T f).val.val u = c • f.val.val u
  rw [hT]
  simp_rw [hf, map_mul, Module.End.mul_apply]
  exact hscalar (μ u v)

end Langlands.RealCoveringGroups

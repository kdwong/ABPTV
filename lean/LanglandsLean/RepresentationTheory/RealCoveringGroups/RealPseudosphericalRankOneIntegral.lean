import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactConvolutionFiniteVectors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneMultiplicityScalars

/-!
# The normalized pseudospherical rank-one integral at every positive real parameter

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The operator acts on the existing smooth compact-finite coinduced representation.
Signed conjugation by the actual Cartan subgroup proves its inducing covariance.
Its normalizing scalar is the centered sine moment on the original inducing space.
-/

noncomputable section

open MeasureTheory Real
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The original compact sine integral preserves the inducing covariance and is normalized
to the identity on the pseudospherical compact extension, for every positive real parameter.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem exists_normalized_real_pseudospherical_rankOne_integral
    {E H K W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W] [CompleteSpace W]
    (C : Subgroup K) (r : ℝ → K) (hr : Continuous r) (hzero : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t) (hπ : r π ∈ C)
    (hconj : ∀ m : C,
      (∀ t : ℝ, r t * (m : K) = (m : K) * r t) ∨
      (∀ t : ℝ, r t * (m : K) = (m : K) * r (-t)))
    (μ₀ : Representation ℂ K W) {κ s : ℝ} (hs : 0 < s) (hκ : |κ| < 1)
    (hweights : ∀ v : W, ∃ v₁ v₂ : W, v = v₁ + v₂ ∧
      (∀ t : ℝ, μ₀ (r t) v₁ =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • v₁) ∧
      ∀ t : ℝ, μ₀ (r t) v₂ =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • v₂) :
    let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K)
      C.subtype (μ₀.comp C.subtype)
    ∃ T : Representation.IntertwiningMap P.toRepresentation P.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val u =
        (centeredSineKernelMoment s κ)⁻¹ • μ₀ (r (-(π / 2)))
          (∫ t in (0 : ℝ)..π, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
            f.val.val (r t * u))) ∧
      ∀ (f : P.toSubmodule) (v : W),
        (∀ u : K, f.val.val u = μ₀ u v) → T f = f := by
  classical
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
  let : FiniteDimensional ℝ W := FiniteDimensional.trans ℝ ℂ W
  let δ := μ₀.comp C.subtype
  let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K) C.subtype δ
  let A := μ₀ (r (-(π / 2)))
  let w (t : ℝ) : ℂ := (Real.sin t ^ (s - 1) : ℝ)
  have hw : IntervalIntegrable w volume 0 π := intervalIntegrable_realSineKernel hs
  have hrπ : r (-π) = (r π)⁻¹ := by
    calc
      r (-π) = (r (-π) * r π) * (r π)⁻¹ := by simp [mul_assoc]
      _ = (r π)⁻¹ := by rw [← hadd, neg_add_cancel, hzero, one_mul]
  let mπ : C := ⟨r (-π), hrπ.symm ▸ C.inv_mem hπ⟩
  have hmap (L : W →ₗ[ℂ] W) (F : ℝ → W) (hF : IntervalIntegrable F volume 0 π) :
      (∫ t in (0 : ℝ)..π, L (F t)) = L (∫ t in (0 : ℝ)..π, F t) :=
    ((L.restrictScalars ℝ).toContinuousLinearMap).intervalIntegral_comp_comm hF
  have hleft (f : P.toSubmodule) (m : C) (u : K) :
      A (∫ t in (0 : ℝ)..π, w t • f.val.val (r t * ((m : K) * u))) =
        δ m (A (∫ t in (0 : ℝ)..π, w t • f.val.val (r t * u))) := by
    have hf (c : C) (x : K) : f.val.val ((c : K) * x) = δ c (f.val.val x) :=
      f.val.property c x
    let F (t : ℝ) := w t • f.val.val (r t * u)
    have hF : IntervalIntegrable F volume 0 π := hw.smul_continuousOn
      (f.property.1.continuous.comp (hr.mul continuous_const)).continuousOn
    rcases hconj m with hplus | hminus
    · have he : (∫ t in (0 : ℝ)..π, w t • f.val.val (r t * ((m : K) * u))) =
          δ m (∫ t in (0 : ℝ)..π, F t) := by
        rw [← hmap (δ m) F hF]
        apply intervalIntegral.integral_congr
        intro t _
        dsimp only [F]
        rw [← mul_assoc, hplus t, mul_assoc, hf, map_smul]
      rw [he]
      change μ₀ (r (-(π / 2))) (μ₀ (m : K) _) =
        μ₀ (m : K) (μ₀ (r (-(π / 2))) _)
      simp only [← Module.End.mul_apply, ← map_mul, hplus]
      rfl
    · let L := δ m * δ mπ
      have he₀ : (∫ t in (0 : ℝ)..π, w t • f.val.val (r t * ((m : K) * u))) =
          ∫ t in (0 : ℝ)..π, L (F (π - t)) := by
        apply intervalIntegral.integral_congr
        intro t _
        have hrt : r (-t) = r (-π) * r (π - t) := by
          rw [← hadd, show -π + (π - t) = -t by ring]
        have hft : f.val.val (r t * ((m : K) * u)) =
            δ m (δ mπ (f.val.val (r (π - t) * u))) := by
          rw [← mul_assoc, hminus t, mul_assoc, hf, hrt, mul_assoc]
          exact congrArg (δ m) (hf mπ _)
        dsimp only
        rw [hft]
        simp only [F, L, w, Real.sin_pi_sub, map_smul, Module.End.mul_apply]
      rw [he₀]
      have hsub := intervalIntegral.integral_comp_sub_left (fun t ↦ L (F t)) π
        (a := (0 : ℝ)) (b := π)
      rw [sub_self, sub_zero] at hsub
      rw [hsub, hmap L F hF]
      change A ((μ₀ (m : K) * μ₀ (mπ : K)) _) = μ₀ (m : K) (A _)
      simp only [A, ← Module.End.mul_apply, ← map_mul]
      have hm : r (-(π / 2)) * ((m : K) * r (-π)) =
          (m : K) * r (-(π / 2)) := by
        rw [← mul_assoc, hminus, mul_assoc, ← hadd]
        congr 2
        ring
      rw [hm]
  obtain ⟨T₀, hT₀⟩ :=
    exists_smooth_kFinite_compact_weightedConvolution_of_intervalIntegrable
      I C C δ δ r hr w 0 π hw A hleft
  let T : Representation.IntertwiningMap P.toRepresentation P.toRepresentation :=
    (centeredSineKernelMoment s κ)⁻¹ • T₀
  have hT (f : P.toSubmodule) (u : K) : (T f).val.val u =
      (centeredSineKernelMoment s κ)⁻¹ • A
        (∫ t in (0 : ℝ)..π, w t • f.val.val (r t * u)) := by
    change (centeredSineKernelMoment s κ)⁻¹ • (T₀ f).val.val u = _
    rw [hT₀]
  refine ⟨T, hT, ?_⟩
  intro f v hf
  apply Subtype.ext
  apply Subtype.ext
  funext u
  rw [hT]
  simp_rw [hf, map_mul, Module.End.mul_apply]
  change rankOneMultiplicityIntegral r μ₀ μ₀ κ s LinearMap.id (μ₀ u v) = μ₀ u v
  obtain ⟨v₁, v₂, he, h₁, h₂⟩ := hweights (μ₀ u v)
  have hnorm := rankOneMultiplicityIntegral_weight_pair r μ₀ μ₀ hs hκ 0 LinearMap.id
    v₁ v₂ (by simpa using h₁) (by simpa using h₂) h₁ h₂
  simpa only [rankOneScalarProduct_zero, one_smul, LinearMap.id_apply, ← he] using hnorm

end Langlands.RealCoveringGroups

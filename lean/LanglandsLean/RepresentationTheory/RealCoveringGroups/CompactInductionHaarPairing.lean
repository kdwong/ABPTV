import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFinitePart
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactHaarTranslationDerivative
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.RepresentationTheory.Coinduced

/-! # The Haar pairing in the compact realization of induction -/

noncomputable section

open Representation MeasureTheory
open scoped ContDiff Manifold ComplexConjugate

namespace Langlands.RealCoveringGroups

variable {C K EK HK V : Type*} [Group C] [Group K] [TopologicalSpace K]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  (i : C →* K) (σ : Representation ℂ C V)

local notation "T" => smoothLocallyFinitePart IK (coind i σ)

private theorem contMDiff_compactInducedValue (f : (T).toSubmodule) :
    ContMDiff IK 𝓘(ℝ, V) ∞ f.val.val := by
  obtain ⟨S, hf, hS, hsm⟩ := f.property
  let v : S.toSubmodule := ⟨f.val, hf⟩
  let ev : S.toSubmodule →ₗ[ℂ] V :=
    (LinearMap.proj (1 : K)).comp ((coindV i σ).subtype.comp S.toSubmodule.subtype)
  have h := contMDiff_linearMap_finite_orbit (I := IK) hS S.toRepresentation hsm ev v
  have he : (fun k : K ↦ ev (S.toRepresentation k v)) = f.val.val := by
    funext k
    change f.val.val (1 * k) = f.val.val k
    rw [one_mul]
  rwa [he] at h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1050000 in
/-- The integral of the pointwise scalar product gives a positive definite
compact-invariant form on the smooth locally finite induced space.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_compactInductionHaarPairing [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableMul K] (μ : Measure K) [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ] [Measure.IsMulRightInvariant μ] :
    ∃ c : InnerProductSpace.Core ℂ (T).toSubmodule,
      (∀ v w, c.inner v w = ∫ k, inner ℂ (v.val.val k) (w.val.val k) ∂μ) ∧
      ∀ k v w, c.inner ((T).toRepresentation k v) ((T).toRepresentation k w) = c.inner v w := by
  let b (v w : (T).toSubmodule) (k : K) : ℂ := inner ℂ (v.val.val k) (w.val.val k)
  have hc (v w : (T).toSubmodule) : Continuous (b v w) :=
    (contMDiff_compactInducedValue i σ v).continuous.inner
      (contMDiff_compactInducedValue i σ w).continuous
  have hi (v w : (T).toSubmodule) : Integrable (b v w) μ :=
    (hc v w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let B (v w : (T).toSubmodule) : ℂ := ∫ k, b v w k ∂μ
  have hRe (v : (T).toSubmodule) :
      (B v v).re = ∫ k, (b v v k).re ∂μ :=
    (integral_re (hi v v)).symm
  have hnn (v : (T).toSubmodule) (k : K) : 0 ≤ (b v v k).re := by
    change 0 ≤ RCLike.re (inner ℂ (v.val.val k) (v.val.val k))
    rw [← norm_sq_eq_re_inner]
    exact sq_nonneg _
  let c : InnerProductSpace.Core ℂ (T).toSubmodule :=
    { inner := B
      conj_inner_symm := fun v w ↦ by
        change conj (B w v) = B v w
        simp only [B, ← integral_conj, b, inner_conj_symm]
      re_inner_nonneg := fun v ↦ by
        change 0 ≤ (B v v).re
        rw [hRe]
        exact integral_nonneg (hnn v)
      add_left := fun v w u ↦ by
        change B (v + w) u = B v u + B w u
        simp only [B]
        rw [← integral_add (hi v u) (hi w u)]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun k ↦ inner_add_left _ _ _
      smul_left := fun v w z ↦ by
        change B (z • v) w = conj z * B v w
        simp only [B, ← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun k ↦ inner_smul_left _ _ _
      definite := fun v hv ↦ by
        by_contra h
        have hn : ∃ k, v.val.val k ≠ 0 := by
          by_contra! hzero
          apply h
          apply Subtype.ext
          apply Subtype.ext
          funext k
          exact hzero k
        obtain ⟨k, hk⟩ := hn
        have hne : (b v v k).re ≠ 0 := ne_of_gt ((re_inner_self_pos (𝕜 := ℂ)).mpr hk)
        have hInt : Integrable (fun k ↦ (b v v k).re) μ :=
          (Complex.continuous_re.comp (hc v v)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hpos := integral_pos_of_integrable_nonneg_nonzero
          (Complex.continuous_re.comp (hc v v)) hInt (hnn v) hne
        change 0 < ∫ x, (b v v x).re ∂μ at hpos
        change B v v = 0 at hv
        rw [← hRe, hv, Complex.zero_re] at hpos
        exact (lt_irrefl _ hpos) }
  refine ⟨c, fun _ _ ↦ rfl, ?_⟩
  intro k v w
  change (∫ x, b v w (x * k) ∂μ) = ∫ x, b v w x ∂μ
  exact integral_mul_right_eq_self (b v w) k

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- If the scalar contribution of the normalized inducing term is the
divergence of the compact translation term, the Haar pairing is invariant
under the specified compact and ambient Lie actions.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_invariant_compactInductionHaarPairing_of_divergence
    {g J : Type*} [Fintype J]
    [CompactSpace K] [ContinuousMul K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableMul K] (μ : Measure K) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (c : J → ℝ → K) (hc : ∀ j, Continuous (c j)) (hc₀ : ∀ j, c j 0 = 1)
    (a : g → J → K → ℝ) (Da : g → J → ℝ → K → ℝ)
    (ha : ∀ X j, Continuous (a X j))
    (hDa : ∀ X j, Continuous fun p : ℝ × K ↦ Da X j p.1 p.2)
    (hda : ∀ X j t k, HasDerivAt (fun s ↦ a X j (c j s * k)) (Da X j t k) t)
    (D : g → K → Module.End ℂ V) (m : g → K → ℝ)
    (hdiv : ∀ X k, (∑ j, Da X j 0 k) = m X k)
    (hD : ∀ X k v w, inner ℂ (D X k v) w + inner ℂ v (D X k w) =
      (m X k : ℂ) * inner ℂ v w)
    (Dv : J → (T).toSubmodule → ℝ → K → V)
    (hDv : ∀ j v, Continuous fun p : ℝ × K ↦ Dv j v p.1 p.2)
    (hdv : ∀ j v t k, HasDerivAt (fun s ↦ v.val.val (c j s * k)) (Dv j v t k) t)
    (A : g → (T).toSubmodule → (T).toSubmodule)
    (hEval : ∀ X v k, (A X v).val.val k =
      D X k (v.val.val k) + ∑ j, a X j k • Dv j v 0 k) :
    ∃ B : InnerProductSpace.Core ℂ (T).toSubmodule,
      (∀ v w, B.inner v w = ∫ k, inner ℂ (v.val.val k) (w.val.val k) ∂μ) ∧
      (∀ k v w, B.inner ((T).toRepresentation k v) ((T).toRepresentation k w) = B.inner v w) ∧
      ∀ X v w, B.inner (A X v) w + B.inner v (A X w) = 0 := by
  obtain ⟨B, hB, hK⟩ := exists_compactInductionHaarPairing (IK := IK) i σ μ
  refine ⟨B, hB, hK, ?_⟩
  intro X v w
  let f (k : K) : ℂ := inner ℂ (v.val.val k) (w.val.val k)
  let Df (j : J) (t : ℝ) (k : K) : ℂ :=
    inner ℂ (Dv j v t k) (w.val.val (c j t * k)) +
      inner ℂ (v.val.val (c j t * k)) (Dv j w t k)
  let b (j : J) (k : K) : ℂ :=
    (Da X j 0 k : ℂ) * f k + (a X j k : ℂ) * Df j 0 k
  have hvalue (u : (T).toSubmodule) : Continuous u.val.val :=
    (contMDiff_compactInducedValue i σ u).continuous
  have hf : Continuous f := (hvalue v).inner (hvalue w)
  have hDf (j : J) : Continuous (fun p : ℝ × K ↦ Df j p.1 p.2) := by
    have hc' : Continuous (fun p : ℝ × K ↦ c j p.1 * p.2) :=
      ((hc j).comp continuous_fst).mul continuous_snd
    exact ((hDv j v).inner ((hvalue w).comp hc')).add
      (((hvalue v).comp hc').inner (hDv j w))
  have hdf (j : J) (t : ℝ) (k : K) :
      HasDerivAt (fun s ↦ f (c j s * k)) (Df j t k) t := by
    simpa only [f, Df, add_comm] using (hdv j v t k).inner ℂ (hdv j w t k)
  have hb (j : J) : (∫ k, b j k ∂μ) = 0 :=
    integral_leftTranslation_product_derivative_eq_zero μ (c j) (hc j) (hc₀ j)
      (fun k ↦ (a X j k : ℂ)) f (fun t k ↦ (Da X j t k : ℂ)) (Df j)
      (Complex.continuous_ofReal.comp (ha X j)) hf
      (Complex.continuous_ofReal.comp (hDa X j)) (hDf j)
      (fun t k ↦ (hda X j t k).ofReal_comp) (hdf j)
  have hbi (j : J) : Integrable (b j) μ := by
    have h0 : Continuous (fun k : K ↦ ((0 : ℝ), k)) :=
      continuous_const.prodMk continuous_id
    have h : Continuous (b j) :=
      ((Complex.continuous_ofReal.comp ((hDa X j).comp h0)).mul hf).add
        ((Complex.continuous_ofReal.comp (ha X j)).mul ((hDf j).comp h0))
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp (k : K) :
      inner ℂ ((A X v).val.val k) (w.val.val k) +
        inner ℂ (v.val.val k) ((A X w).val.val k) = ∑ j, b j k := by
    rw [hEval X v k, hEval X w k, inner_add_left, inner_add_right, sum_inner, inner_sum,
      add_add_add_comm, hD, ← Finset.sum_add_distrib]
    change (m X k : ℂ) * f k +
        (∑ j, (inner ℂ (a X j k • Dv j v 0 k) (w.val.val k) +
          inner ℂ (v.val.val k) (a X j k • Dv j w 0 k))) = _
    have he (j : J) :
        inner ℂ (a X j k • Dv j v 0 k) (w.val.val k) +
          inner ℂ (v.val.val k) (a X j k • Dv j w 0 k) =
          (a X j k : ℂ) * Df j 0 k := by
      rw [← algebraMap_smul ℂ (a X j k) (Dv j v 0 k),
        ← algebraMap_smul ℂ (a X j k) (Dv j w 0 k),
        RCLike.algebraMap_eq_ofReal, inner_smul_real_left, inner_smul_real_right,
        ← smul_add, Complex.real_smul]
      simp only [Df, hc₀, one_mul]
    simp only [he, b, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, hdiv]
  have hi (u z : (T).toSubmodule) :
      Integrable (fun k ↦ inner ℂ (u.val.val k) (z.val.val k)) μ :=
    ((hvalue u).inner (hvalue z)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hB, hB, ← integral_add (hi (A X v) w) (hi v (A X w))]
  calc
    _ = ∫ k, ∑ j, b j k ∂μ := integral_congr_ae (Filter.Eventually.of_forall hp)
    _ = ∑ j, ∫ k, b j k ∂μ := integral_finsetSum _ (fun j _ ↦ hbi j)
    _ = 0 := Finset.sum_eq_zero (fun j _ ↦ hb j)

end Langlands.RealCoveringGroups

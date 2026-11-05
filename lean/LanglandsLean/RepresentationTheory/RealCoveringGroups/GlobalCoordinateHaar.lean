import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Haar measure in global coordinates

The home entry is `unitary_shimura.cocharacter_conjugation`.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace Langlands.RealCoveringGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem withDensity_image_eq_mul_of_weighted_jacobian
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E ≃ₜ E) (D : E → E →L[ℝ] E)
    (hD : ∀ x, HasFDerivAt f (D x) x)
    (d : E → ℝ≥0∞) (hd : Measurable d) (c : ℝ≥0∞)
    (h : ∀ x, ENNReal.ofReal |LinearMap.det (D x).toLinearMap| * d (f x) = c * d x)
    (s : Set E) (hs : MeasurableSet s) :
    μ.withDensity d (f '' s) = c * μ.withDensity d s := by
  have hfs : MeasurableSet (f '' s) := f.measurableEmbedding.measurableSet_image.mpr hs
  rw [withDensity_apply _ hs, withDensity_apply _ hfs,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs
      (fun x _ ↦ (hD x).hasFDerivWithinAt) f.injective.injOn d]
  simp_rw [h]
  exact lintegral_const_mul c hd

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- In global smooth coordinates carrying zero to the identity, the
density determined by the derivatives of left translations yields a Haar
measure. A linearized group automorphism scales this measure on image
sets by its absolute determinant.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_haar_with_linearized_automorphism_scaling
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : E ≃ₜ G) (he : e 0 = 1)
    (hmul : ContDiff ℝ ∞ (fun p : E × E ↦ e.symm (e p.1 * e p.2))) :
    ∃ ν : Measure G, ν.IsHaarMeasure ∧
      ∀ (a : G ≃* G) (T : E ≃L[ℝ] E), (∀ x, a (e x) = e (T x)) →
        ∀ s : Set G, MeasurableSet s →
          ν (a '' s) = ENNReal.ofReal |LinearMap.det T.toLinearMap| * ν s := by
  let L (g : G) : E ≃ₜ E := e.trans (({
    toEquiv := Equiv.mulLeft g
    continuous_toFun := continuous_const.mul continuous_id
    continuous_invFun := continuous_const.mul continuous_id } : G ≃ₜ G).trans e.symm)
  have hL (g : G) (y : E) : L g y = e.symm (g * e y) := rfl
  have hLe (g : G) (y : E) : e (L g y) = g * e y := by rw [hL, e.apply_symm_apply]
  have hL0 (x : E) : L (e x) 0 = x := by rw [hL, he, mul_one, e.symm_apply_apply]
  have hLs (g : G) : ContDiff ℝ ∞ (L g) := by
    have h := hmul.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun y : E ↦ (e.symm g, y)))
    simpa only [Function.comp_def, e.apply_symm_apply, ← hL] using h
  let J (x : E) := fderiv ℝ (L (e x)) 0
  have hJ : Continuous J := by
    let C (p : E × E) := e.symm (e p.1 * e p.2)
    let i : E →L[ℝ] E × E := ContinuousLinearMap.inr ℝ E E
    have hJ' (x : E) : J x = (fderiv ℝ C (x, 0)).comp i := by
      have hi : HasFDerivAt (fun y : E ↦ (x, y)) i 0 := by
        have h := i.hasFDerivAt (x := (0 : E))
        simpa [i] using h.const_add ((x, 0) : E × E)
      have hh : HasFDerivAt C (fderiv ℝ C (x, 0)) (x, 0) :=
        ((hmul.differentiable (by simp)) (x, 0)).hasFDerivAt
      exact (hh.comp (0 : E) hi).fderiv
    rw [show J = (fun x : E ↦ (fderiv ℝ C (x, 0)).comp i) from funext hJ']
    exact ((hmul.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_comp
      continuous_const
  have hcomp (g : G) (x : E) : J (L g x) = (fderiv ℝ (L g) x).comp (J x) := by
    have hEq : (L g) ∘ (L (e x)) = L (e (L g x)) := by
      funext y
      apply e.injective
      rw [Function.comp_apply, hLe, hLe, hLe, hLe, mul_assoc]
    have hg : HasFDerivAt (L g) (fderiv ℝ (L g) x) (L (e x) 0) := by
      rw [hL0]
      exact ((hLs g).differentiable (by simp) x).hasFDerivAt
    have h := (hg.comp (0 : E) ((hLs (e x)).differentiable (by simp) 0).hasFDerivAt).fderiv
    rw [hEq] at h
    exact h
  have hJ0 : J 0 = ContinuousLinearMap.id ℝ E := by
    have hEq : (L (e (0 : E)) : E → E) = id := by
      funext y
      rw [hL, he, one_mul, e.symm_apply_apply]
      rfl
    simp [J, hEq]
  have hdet0 (x : E) : (J x).det ≠ 0 := by
    have hzero : L (e x)⁻¹ x = 0 := by rw [hL, inv_mul_cancel, ← he, e.symm_apply_apply]
    have hh := hcomp (e x)⁻¹ x
    rw [hzero, hJ0] at hh
    have hd := congrArg ContinuousLinearMap.det hh
    change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) =
      LinearMap.det ((fderiv ℝ (L (e x)⁻¹) x).toLinearMap.comp (J x).toLinearMap) at hd
    rw [LinearMap.det_id, LinearMap.det_comp] at hd
    intro hz
    change LinearMap.det (J x).toLinearMap = 0 at hz
    rw [hz, mul_zero] at hd
    exact one_ne_zero hd
  let w (x : E) : ℝ := |(J x).det|⁻¹
  have hw : Continuous w :=
    (ContinuousLinearMap.continuous_det.comp hJ).abs.inv₀ (fun x ↦ abs_ne_zero.mpr (hdet0 x))
  have hwpos (x : E) : 0 < w x := inv_pos.mpr (abs_pos.mpr (hdet0 x))
  let d (x : E) := ENNReal.ofReal (w x)
  have hd : Measurable d := hw.measurable.ennreal_ofReal
  let ν := Measure.map e (μ.withDensity d)
  have hweight (g : G) (x : E) :
      ENNReal.ofReal |(fderiv ℝ (L g) x).det| * d (L g x) = d x := by
    have hdet : (J (L g x)).det = (fderiv ℝ (L g) x).det * (J x).det := by
      rw [hcomp]
      exact LinearMap.det_comp _ _
    have hne : (fderiv ℝ (L g) x).det ≠ 0 := by
      intro h
      apply hdet0 (L g x)
      rw [hdet, h, zero_mul]
    change ENNReal.ofReal |(fderiv ℝ (L g) x).det| * ENNReal.ofReal (|(J (L g x)).det|⁻¹) =
      ENNReal.ofReal (|(J x).det|⁻¹)
    rw [← ENNReal.ofReal_mul (abs_nonneg _), hdet, abs_mul, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (abs_ne_zero.mpr hne), one_mul]
  have hImage (g : G) (s : Set E) (hs : MeasurableSet s) :
      μ.withDensity d (L g '' s) = μ.withDensity d s := by
    simpa only [one_mul] using withDensity_image_eq_mul_of_weighted_jacobian μ (L g)
      (fderiv ℝ (L g)) (fun x ↦ ((hLs g).differentiable (by simp) x).hasFDerivAt) d hd 1
      (fun x ↦ by rw [hweight, one_mul]) s hs
  have hpush (s : Set G) (hs : MeasurableSet s) : ν s = μ.withDensity d (e ⁻¹' s) :=
    Measure.map_apply e.continuous.measurable hs
  refine ⟨ν, ?_, ?_⟩
  · refine {
      map_mul_left_eq_self := ?_
      lt_top_of_isCompact := ?_
      open_pos := ?_ }
    · intro s hs
      have hK : IsCompact (e ⁻¹' s) := e.isCompact_preimage.mpr hs
      rw [hpush _ hs.isClosed.measurableSet, withDensity_apply _ hK.isClosed.measurableSet]
      obtain hK0 | hK0 := Set.eq_empty_or_nonempty (e ⁻¹' s)
      · simp [hK0]
      obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hK0 hw.continuousOn
      have hbound : ∀ᵐ y ∂(μ.restrict (e ⁻¹' s)), d y ≤ ENNReal.ofReal (w x) :=
        (ae_restrict_mem hK.isClosed.measurableSet).mono (fun y hy ↦ ENNReal.ofReal_le_ofReal (hmax hy))
      calc
        _ ≤ ∫⁻ _ in e ⁻¹' s, ENNReal.ofReal (w x) ∂μ := lintegral_mono_ae hbound
        _ < (⊤ : ℝ≥0∞) := by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top
    · intro g
      apply Measure.ext
      intro s hs
      have hg : Measurable (fun x : G ↦ g * x) := (continuous_const.mul continuous_id).measurable
      rw [Measure.map_apply hg hs, hpush _ (hg hs), hpush _ hs]
      have h := hImage g (e ⁻¹' ((fun x : G ↦ g * x) ⁻¹' s)) (e.continuous.measurable (hg hs))
      have hEq : L g '' (e ⁻¹' ((fun x : G ↦ g * x) ⁻¹' s)) = e ⁻¹' s := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          change g * e x ∈ s at hx
          change e (L g x) ∈ s
          rwa [hLe]
        · intro hy
          refine ⟨(L g).symm y, ?_, (L g).apply_symm_apply y⟩
          change g * e ((L g).symm y) ∈ s
          rw [← hLe, (L g).apply_symm_apply]
          exact hy
      rw [hEq] at h
      exact h.symm
    · intro s hs hne
      have ht : IsOpen (e ⁻¹' s) := hs.preimage e.continuous
      have htn : (e ⁻¹' s).Nonempty := hne.preimage e.surjective
      rw [hpush _ hs.measurableSet, withDensity_apply _ ht.measurableSet]
      by_contra! h
      have h0 : (∫⁻ x in e ⁻¹' s, d x ∂μ) = 0 := h
      have hAE := (lintegral_eq_zero_iff hd).mp h0
      have hFalse : ∀ᵐ x ∂(μ.restrict (e ⁻¹' s)), False :=
        hAE.mono fun x hx ↦ (ENNReal.ofReal_pos.mpr (hwpos x)).ne' hx
      have hμ : μ (e ⁻¹' s) = 0 := by
        simpa [ae_iff, Measure.restrict_apply] using hFalse
      exact (ht.measure_pos μ htn).ne' hμ
  · intro a T hT s hs
    have hconj (x y : E) : T (L (e x) y) = L (e (T x)) (T y) := by
      apply e.injective
      rw [← hT, hLe, map_mul, hT, hT, hLe]
    have hJconj (x : E) : T.toContinuousLinearMap.comp (J x) =
        (J (T x)).comp T.toContinuousLinearMap := by
      have hh : (fun y : E ↦ T (L (e x) y)) = fun y : E ↦ L (e (T x)) (T y) := funext (hconj x)
      have hl := (T.toContinuousLinearMap.hasFDerivAt (x := L (e x) 0)).comp (0 : E)
        ((hLs (e x)).differentiable (by simp) 0).hasFDerivAt
      have hr := ((hLs (e (T x))).differentiable (by simp) (T 0)).hasFDerivAt.comp (0 : E)
        (T.toContinuousLinearMap.hasFDerivAt (x := (0 : E)))
      rw [map_zero] at hr
      exact hl.fderiv.symm.trans ((congrArg (fun f : E → E ↦ fderiv ℝ f 0) hh).trans hr.fderiv)
    have hdetT : T.toContinuousLinearMap.det ≠ 0 := by
      exact T.toLinearEquiv.isUnit_det'.ne_zero
    have hpres (x : E) : d (T x) = d x := by
      have hh := congrArg ContinuousLinearMap.det (hJconj x)
      change LinearMap.det (T.toLinearMap.comp (J x).toLinearMap) =
        LinearMap.det ((J (T x)).toLinearMap.comp T.toLinearMap) at hh
      have h : T.toContinuousLinearMap.det * (J x).det =
          (J (T x)).det * T.toContinuousLinearMap.det := by
        rw [LinearMap.det_comp, LinearMap.det_comp] at hh
        exact hh
      rw [mul_comm (J (T x)).det] at h
      have heq := mul_left_cancel₀ hdetT h
      simp [d, w, heq]
    have ha : MeasurableSet (a '' s) := by
      have hEq : a '' s = e '' (T '' (e ⁻¹' s)) := by
        calc
          _ = a '' (e '' (e ⁻¹' s)) := congrArg (fun t : Set G ↦ a '' t)
            (e.surjective.image_preimage s).symm
          _ = _ := by simp only [Set.image_image, hT]
      rw [hEq]
      exact e.measurableEmbedding.measurableSet_image.mpr
        (T.toHomeomorph.measurableEmbedding.measurableSet_image.mpr (e.continuous.measurable hs))
    have heq : e ⁻¹' (a '' s) = T '' (e ⁻¹' s) := by
      ext y
      constructor
      · rintro ⟨g, hg, hgy⟩
        refine ⟨e.symm g, by simpa using hg, e.injective ?_⟩
        rw [← hT, e.apply_symm_apply, hgy]
      · rintro ⟨z, hz, rfl⟩
        exact ⟨e z, hz, hT z⟩
    rw [hpush _ ha, hpush _ hs, heq]
    exact withDensity_image_eq_mul_of_weighted_jacobian μ T.toHomeomorph
      (fun _ ↦ T.toContinuousLinearMap) (fun _ ↦ T.toContinuousLinearMap.hasFDerivAt)
      d hd (ENNReal.ofReal |LinearMap.det T.toLinearMap|)
      (fun x ↦ congrArg (fun r ↦ ENNReal.ofReal |LinearMap.det T.toLinearMap| * r) (hpres x)) _ (e.continuous.measurable hs)

end Langlands.RealCoveringGroups

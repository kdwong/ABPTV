import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime

/-!
# Smooth one-parameter subgroups from actual integral curves

The home node is `unitary_shimura.one_parameter_subgroups`, in
`RepresentationTheory.RealCoveringGroups`.

Local existence for the actual left-invariant vector field, actual left
translations, and the existing uniform-time theorem construct the curve.
Integral-curve uniqueness proves the subgroup law. Smoothness is proved in
the actual tangent charts using ordinary differential-equation regularity at
every finite order. No curve, exponential, or integration assertion is assumed.

## Conversion glossary

`GroupLieAlgebra I G`, `mulInvariantVectorField`, `IsMIntegralCurve`,
`TangentSpace`, and `mfderiv` are the existing Mathlib constructions.
The derivative direction is the usual real tangent vector one. The equation
`γ 0 = 1` identifies its output fibre with the tangent space at the identity.
The private coordinate field is the actual `tangentCoordChange` expression of
that same vector field. Equalities explicitly typed in the normed model spaces
only record the existing tangent-coordinate identifications and the given
basepoint equality; they do not supply an independent derivative.

The kernel in the injectivity theorem is the existing `MonoidHom.ker`, with
its inherited subgroup topology. The finite-kernel corollary uses the existing
finite Hausdorff-space discrete-topology instance.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Function Bundle
namespace Langlands.RealCoveringGroups
variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

local instance smoothOneParameterLieGroupMinSmoothness : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

private theorem left_mdiff (g : G) : MDifferentiable I I (g * ·) :=
  (contMDiff_mul_left (I := I) (n := ∞)).mdifferentiable (by simp)

private theorem invariant_pushforward (X : GroupLieAlgebra I G) (g h : G) :
    mfderiv I I (g * ·) h (mulInvariantVectorField (I := I) X h) =
      mulInvariantVectorField (I := I) X (g * h) := by
  have hc := mfderiv_comp (I := I) (I' := I) (I'' := I) (1 : G)
    (left_mdiff g (h * 1)) (left_mdiff h 1)
  have heq : (g * ·) ∘ (h * ·) = ((g * h) * ·) := by
    ext x
    simp [mul_assoc]
  rw [heq, mul_one] at hc
  exact congrArg (fun f ↦ f X) hc.symm

set_option backward.isDefEq.respectTransparency false in
private theorem integral_translate {γ : ℝ → G} {s : Set ℝ}
    (X : GroupLieAlgebra I G) (hγ : IsMIntegralCurveOn γ (mulInvariantVectorField (I := I) X) s)
    (g : G) : IsMIntegralCurveOn (fun t ↦ g * γ t) (mulInvariantVectorField (I := I) X) s := by
  intro t ht
  have hc := (left_mdiff g (γ t)).hasMFDerivAt.comp_hasMFDerivWithinAt t (hγ t ht)
  apply hc.congr_mfderiv
  apply ContinuousLinearMap.ext_ring
  change mfderiv I I (g * ·) (γ t) ((1 : ℝ) • mulInvariantVectorField (I := I) X (γ t)) =
    (1 : ℝ) • mulInvariantVectorField (I := I) X (g * γ t)
  rw [one_smul, one_smul]
  exact invariant_pushforward X g (γ t)

private theorem integral_translate_global {γ : ℝ → G}
    (X : GroupLieAlgebra I G) (hγ : IsMIntegralCurve γ (mulInvariantVectorField (I := I) X))
    (g : G) : IsMIntegralCurve (fun t ↦ g * γ t) (mulInvariantVectorField (I := I) X) := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn] at *
  exact integral_translate X hγ g

private theorem invariant_C1 (X : GroupLieAlgebra I G) :
    ContMDiff I I.tangent 1
      (fun g : G ↦ (⟨g, mulInvariantVectorField (I := I) X g⟩ : TangentBundle I G)) := by
  exact (contMDiff_mulInvariantVectorField (I := I) X).of_le (by
    rw [minSmoothness_of_isRCLikeNormedField]
    norm_num)

private theorem exists_global_integral_hom [CompleteSpace E] [BoundarylessManifold I G] [T2Space G]
    (X : GroupLieAlgebra I G) :
    ∃ γ : ℝ → G, γ 0 = 1 ∧ IsMIntegralCurve γ (mulInvariantVectorField (I := I) X) ∧
      ∀ s t : ℝ, γ (s + t) = γ s * γ t := by
  have hv := invariant_C1 X
  obtain ⟨γ, h0, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless
    (I := I) (t₀ := 0) (x₀ := (1 : G)) hv.contMDiffAt
  obtain ⟨ε, hε, hlocal⟩ := isMIntegralCurveAt_iff'.mp hγ
  have hlocal' : IsMIntegralCurveOn γ (mulInvariantVectorField (I := I) X) (Ioo (-ε) ε) := by
    simpa only [Real.ball_eq_Ioo, zero_sub, zero_add] using hlocal
  obtain ⟨η, hη0, hη⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn
    hv hε (fun g : G ↦ ⟨fun t ↦ g * γ t, by simp [h0], integral_translate X hlocal' g⟩)
    (1 : G)
  refine ⟨η, hη0, hη, ?_⟩
  intro s t
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv
    (hη.comp_add s) (integral_translate_global X hη (η s))
    (by simp [hη0])
  simpa only [Function.comp_apply, add_comm t s] using congrFun heq t


set_option backward.isDefEq.respectTransparency false in
private theorem one_parameter_derivative {γ : ℝ → G}
    (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hm : ∀ s t : ℝ, γ (s + t) = γ s * γ t) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) =
      mulInvariantVectorField (I := I) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) (γ t) := by
  have hadd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ t + u) 0 =
      ContinuousLinearMap.id ℝ ℝ :=
    ((hasFDerivAt_id (0 : ℝ)).const_add t).hasMFDerivAt.mfderiv
  have hsum := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I) (0 : ℝ)
    (hs.mdifferentiableAt (x := t + 0) (by simp))
    (((hasFDerivAt_id (0 : ℝ)).const_add t).hasMFDerivAt.mdifferentiableAt)
  have hmul := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := I) (0 : ℝ)
    (left_mdiff (γ t) (γ 0)) (hs.mdifferentiableAt (x := 0) (by simp))
  have heq : γ ∘ (fun u : ℝ ↦ t + u) = (γ t * ·) ∘ γ := by
    ext u
    exact hm t u
  have hadd1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ t + u) 0 (1 : ℝ) = (1 : ℝ) := by
    rw [hadd]
    rfl
  have hsum1 := congrArg (fun f ↦ f (1 : ℝ)) hsum
  change mfderiv 𝓘(ℝ, ℝ) I (γ ∘ (fun u : ℝ ↦ t + u)) 0 (1 : ℝ) =
    mfderiv 𝓘(ℝ, ℝ) I γ (t + 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ t + u) 0 (1 : ℝ)) at hsum1
  rw [hadd1, add_zero] at hsum1
  have hmul1 := congrArg (fun f ↦ f (1 : ℝ)) hmul
  change mfderiv 𝓘(ℝ, ℝ) I ((γ t * ·) ∘ γ) 0 (1 : ℝ) =
    mfderiv I I (γ t * ·) (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) at hmul1
  rw [← heq, hsum1, h0] at hmul1
  exact hmul1

set_option backward.isDefEq.respectTransparency false in
private theorem one_parameter_integral {γ : ℝ → G}
    (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hm : ∀ s t : ℝ, γ (s + t) = γ s * γ t) :
    IsMIntegralCurve γ
      (mulInvariantVectorField (I := I) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ))) := by
  intro t
  apply (hs.mdifferentiableAt (x := t) (by simp)).hasMFDerivAt.congr_mfderiv
  apply ContinuousLinearMap.ext_ring
  change mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) =
    (1 : ℝ) • mulInvariantVectorField (I := I) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) (γ t)
  rw [one_smul]
  exact one_parameter_derivative hs h0 hm t

/-- Two actual smooth one-parameter subgroups of a Hausdorff boundaryless real Lie group are equal when their actual tangent generators agree.

Blueprint: unitary_shimura.one_parameter_subgroups
-/
theorem smooth_oneParameter_eq_of_mfderiv_eq [BoundarylessManifold I G] [T2Space G] {γ δ : ℝ → G}
    (hγs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hδs : ContMDiff 𝓘(ℝ, ℝ) I ∞ δ)
    (hγ0 : γ 0 = 1) (hδ0 : δ 0 = 1)
    (hγm : ∀ s t : ℝ, γ (s + t) = γ s * γ t)
    (hδm : ∀ s t : ℝ, δ (s + t) = δ s * δ t)
    (hder : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) I δ 0 (1 : ℝ)) : γ = δ := by
  have hγ := one_parameter_integral hγs hγ0 hγm
  rw [hder] at hγ
  exact isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (invariant_C1 _) hγ
    (one_parameter_integral hδs hδ0 hδm) (hγ0.trans hδ0.symm)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem invariant_Cinfty (v : GroupLieAlgebra I G) :
    ContMDiff I I.tangent ∞
      (fun g : G ↦ (⟨g, mulInvariantVectorField v g⟩ : TangentBundle I G)) := by
  let fg : G → TangentBundle I G := fun g ↦ TotalSpace.mk' E g 0
  have sfg : ContMDiff I I.tangent ∞ fg := contMDiff_zeroSection _ _
  let fv : G → TangentBundle I G := fun _ ↦ TotalSpace.mk' E 1 v
  have sfv : ContMDiff I I.tangent ∞ fv := contMDiff_const
  let F₁ : G → (TangentBundle I G × TangentBundle I G) := fun g ↦ (fg g, fv g)
  have S₁ : ContMDiff I (I.tangent.prod I.tangent) ∞ F₁ := sfg.prodMk sfv
  let F₂ : (TangentBundle I G × TangentBundle I G) → TangentBundle (I.prod I) (G × G) :=
    (equivTangentBundleProd I G I G).symm
  have S₂ : ContMDiff (I.tangent.prod I.tangent) (I.prod I).tangent ∞ F₂ :=
    contMDiff_equivTangentBundleProd_symm
  let F₃ : TangentBundle (I.prod I) (G × G) → TangentBundle I G :=
    tangentMap (I.prod I) I (fun p : G × G ↦ p.1 * p.2)
  have S₃ : ContMDiff (I.prod I).tangent I.tangent ∞ F₃ := by
    apply ContMDiff.contMDiff_tangentMap _ (m := ∞) le_rfl
    simpa using contMDiff_mul I ∞
  let S := (S₃.comp S₂).comp S₁
  convert! S with g
  · simp [F₁, F₂, F₃, fg, fv]
  · simp only [Function.comp_apply, tangentMap, F₃, F₂, F₁, fg, fv]
    rw [mfderiv_prod_eq_add_apply ((contMDiff_mul I ∞).mdifferentiableAt (by simp))]
    simp +instances [mulInvariantVectorField]

private theorem integral_smooth [CompleteSpace E] [BoundarylessManifold I G]
    {v : (g : G) → TangentSpace I g} {γ : ℝ → G}
    (hv : ContMDiff I I.tangent ∞ (fun g : G ↦ (⟨g, v g⟩ : TangentBundle I G)))
    (hγ : IsMIntegralCurve γ v) : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
  intro t₀
  apply contMDiffAt_infty.mpr
  intro n
  rw [contMDiffAt_iff]
  refine ⟨hγ.continuous.continuousAt, ?_⟩
  let e := extChartAt I (γ t₀)
  let y : ℝ → E := e ∘ γ
  let w : E → E := fun z ↦ tangentCoordChange I (e.symm z) (γ t₀) (e.symm z) (v (e.symm z))
  have hw := ((contMDiffAt_iff.mp (hv (γ t₀))).2.contDiffAt
    (range_mem_nhds_isInteriorPoint (BoundarylessManifold.isInteriorPoint (I := I) (x := γ t₀)))).snd
  change ContDiffAt ℝ ∞ w (e (γ t₀)) at hw
  have hwn : ContDiffAt ℝ (n : ℕ∞ω) w (e (γ t₀)) := hw.of_le (by exact ENat.LEInfty.out)
  obtain ⟨u, hu, hwu⟩ := hwn.contDiffOn le_rfl (by intro h; norm_cast at h)
  have hycont : ContinuousAt y t₀ :=
    (continuousAt_extChartAt (I := I) (x := γ t₀)).comp hγ.continuous.continuousAt
  have hmem : ∀ᶠ t in nhds t₀, y t ∈ u := hycont.preimage_mem_nhds hu
  have hsrc : ∀ᶠ t in nhds t₀, γ t ∈ e.source :=
    hγ.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (γ t₀))
  have hder : ∀ᶠ t in nhds t₀, HasDerivAt y (w (y t)) t := by
    filter_upwards [(hγ.isMIntegralCurveAt t₀).eventually_hasDerivAt, hsrc] with t ht hts
    change HasDerivAt y (tangentCoordChange I (γ t) (γ t₀) (γ t) (v (γ t))) t at ht
    convert ht using 1
    change tangentCoordChange I (e.symm (e (γ t))) (γ t₀) (e.symm (e (γ t)))
      (v (e.symm (e (γ t)))) = _
    rw [e.left_inv hts]
  obtain ⟨ε, hε, hprops⟩ := Metric.eventually_nhds_iff_ball.mp (hder.and hmem)
  let a := t₀ - ε / 2
  let b := t₀ + ε / 2
  have hsub : Icc a b ⊆ Metric.ball t₀ ε := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [a, b] at ht
    constructor <;> linarith [ht.1, ht.2]
  have hfield : ContDiffOn ℝ (n : ℕ∞ω) (Function.uncurry (fun (_ : ℝ) (z : E) ↦ w z))
      ((Icc a b) ×ˢ u) :=
    hwu.comp contDiff_snd.contDiffOn (fun p hp ↦ hp.2)
  have hy := ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := (n : ℕ∞)) hfield
    (fun t ht ↦ ((hprops t (hsub ht)).1).hasDerivWithinAt)
    (fun t ht ↦ (hprops t (hsub ht)).2)
  have ht₀ : Icc a b ∈ nhds t₀ := Icc_mem_nhds (by dsimp [a]; linarith)
    (by dsimp [b]; linarith)
  have hysmooth := hy.contDiffAt ht₀
  simpa [y, e, mfld_simps, chartAt_self_eq] using hysmooth.contDiffWithinAt


omit [LieGroup I ∞ G] in
private theorem invariant_at_one (X : GroupLieAlgebra I G) :
    mulInvariantVectorField (I := I) X (1 : G) = X := by
  have heq : (fun g : G ↦ 1 * g) = id := by
    ext g
    exact one_mul g
  change mfderiv I I (fun g : G ↦ 1 * g) (1 : G) X = X
  rw [heq, mfderiv_id]
  rfl

/-- Every actual Lie-algebra vector of a Hausdorff boundaryless real Lie group with complete model space generates a unique smooth one-parameter subgroup.

Blueprint: unitary_shimura.one_parameter_subgroups
-/
theorem exists_unique_smooth_oneParameter [CompleteSpace E] [BoundarylessManifold I G] [T2Space G]
    (X : GroupLieAlgebra I G) :
    ∃! γ : ℝ → G, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ γ 0 = 1 ∧
      (∀ s t : ℝ, γ (s + t) = γ s * γ t) ∧
      mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = X := by
  obtain ⟨γ, h0, hγ, hm⟩ := exists_global_integral_hom X
  have hs := integral_smooth (invariant_Cinfty X) hγ
  have hd : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = X := by
    rw [(hγ 0).mfderiv]
    change (1 : ℝ) • mulInvariantVectorField (I := I) X (γ 0) = X
    rw [one_smul, h0, invariant_at_one]
  refine ⟨γ, ⟨hs, h0, hm, hd⟩, ?_⟩
  intro δ hδ
  exact smooth_oneParameter_eq_of_mfderiv_eq hδ.1 hs hδ.2.1 h0 hδ.2.2.1 hm
    (hδ.2.2.2.trans hd.symm)


variable {F H' D : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [Group D] [TopologicalSpace D] [ChartedSpace H' D] [LieGroup J ∞ D]

/-- The actual differential of a smooth homomorphism with discrete actual kernel is injective; the source model space is complete.

Blueprint: unitary_shimura.one_parameter_subgroups
-/
theorem injective_mfderiv_of_discrete_ker [CompleteSpace E] [BoundarylessManifold I G] [T2Space G]
    [BoundarylessManifold J D] [T2Space D]
    (i : G →* D) [DiscreteTopology i.ker] (hi : ContMDiff I J ∞ i) :
    Function.Injective (mfderiv I J i (1 : G)) := by
  change Function.Injective (mfderiv I J i (1 : G)).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro X hX
  obtain ⟨γ, ⟨hγs, hγ0, hγm, hγd⟩, _⟩ := exists_unique_smooth_oneParameter (I := I) X
  have hprojder : mfderiv 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ i (γ t)) 0 (1 : ℝ) = 0 := by
    have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := J) (0 : ℝ)
      (hi.mdifferentiableAt (x := γ 0) (by simp))
      (hγs.mdifferentiableAt (x := 0) (by simp))
    have heval := congrArg (fun A ↦ A (1 : ℝ)) hc
    change mfderiv 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ i (γ t)) 0 (1 : ℝ) =
      mfderiv I J i (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) at heval
    let A₀ : E → F := fun Y ↦ mfderiv I J i (γ 0) Y
    let A : E → F := fun Y ↦ mfderiv I J i (1 : G) Y
    have heval' : @Eq F (mfderiv 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ i (γ t)) 0 (1 : ℝ))
        (A₀ (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ))) := heval
    have hd' : @Eq E (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) X := hγd
    have hstep : @Eq F (A₀ (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ))) (A₀ X) :=
      congrArg A₀ hd'
    have hchange : @Eq F (A₀ X) (A X) := by
      dsimp only [A₀, A]
      rw [hγ0]
    have hX' : @Eq F (A X) 0 := hX
    exact heval'.trans (hstep.trans (hchange.trans hX'))
  have hproj : (fun t : ℝ ↦ i (γ t)) = (fun _ : ℝ ↦ (1 : D)) := by
    apply smooth_oneParameter_eq_of_mfderiv_eq (I := J) (hi.comp hγs) contMDiff_const
      (by simp [hγ0]) rfl
      (by
        intro s t
        change i (γ (s + t)) = i (γ s) * i (γ t)
        rw [hγm, map_mul])
      (by intro s t; simp)
    change @Eq F _ _
    have hz : mfderiv 𝓘(ℝ, ℝ) J (fun _ : ℝ ↦ (1 : D)) 0 (1 : ℝ) = (0 : F) := by
      rw [mfderiv_const]
      rfl
    exact hprojder.trans hz.symm
  let κ : ℝ → i.ker := fun t ↦ ⟨γ t, by
    change i (γ t) = 1
    exact congrFun hproj t⟩
  have hκ : Continuous κ := hγs.continuous.subtype_mk _
  have hκconst := (IsLocallyConstant.iff_continuous κ).mpr hκ
  have heq (t : ℝ) : γ t = γ 0 :=
    congrArg (fun z : i.ker ↦ (z : G)) (hκconst.apply_eq_of_preconnectedSpace t 0)
  have hγconst : γ = fun _ : ℝ ↦ (1 : G) := by
    ext t
    exact (heq t).trans hγ0
  have hd' : @Eq E (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) X := hγd
  rw [hγconst] at hd'
  have hz : mfderiv 𝓘(ℝ, ℝ) I (fun _ : ℝ ↦ (1 : G)) 0 (1 : ℝ) = (0 : E) := by
    rw [mfderiv_const]
    rfl
  exact hd'.symm.trans hz


/-- A finite actual kernel is discrete in the Hausdorff source, so the actual
smooth group homomorphism has injective differential.

Blueprint: unitary_shimura.one_parameter_subgroups
-/
theorem injective_mfderiv_of_finite_ker [CompleteSpace E] [BoundarylessManifold I G]
    [T2Space G] [BoundarylessManifold J D] [T2Space D]
    (i : G →* D) [Finite i.ker] (hi : ContMDiff I J ∞ i) :
    Function.Injective (mfderiv I J i (1 : G)) :=
  injective_mfderiv_of_discrete_ker i hi

end Langlands.RealCoveringGroups

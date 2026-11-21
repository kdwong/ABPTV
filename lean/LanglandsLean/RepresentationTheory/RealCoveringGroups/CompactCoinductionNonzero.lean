import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactScalarMatrixCoefficients
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactPeakIntegral
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

/-! # Nonzero evaluation in smooth locally finite compact coinduction -/

noncomputable section

open Representation MeasureTheory
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance (priority := 25) compactCoinductionNonzeroModuleReal
    (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance (priority := 25) compactCoinductionNonzeroScalarTower
    (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- A nonnegative scalar coefficient with strict maximum at the identity
on the compact inducing group gives a nonzero vector in smooth locally
finite coinduction of each nonzero finite-dimensional coefficient.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_smoothCompactCoinduced_eval_ne_zero_of_peak
    {C K E H V : Type*} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [CompactSpace C] [MeasurableSpace C] [BorelSpace C] [MeasurableMul C]
    [Group K] [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {IK : ModelWithCorners ℝ E H} [ChartedSpace H K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ V] (μ : Measure C) [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ] [Measure.IsMulLeftInvariant μ]
    (i : C →* K) (hi : Continuous i) (q : K → ℝ) (hq : Continuous q)
    (hq₀ : ∀ k, 0 ≤ q k) (hq₁ : q 1 = 1) (hpeak : ∀ c ≠ 1, q (i c) < 1)
    (hqsm : trivialCoinducedScalar (fun k ↦ (q k : ℂ)) ∈
      smoothLocallyFinitePart IK (coind (1 : PUnit.{1} →* K) (Representation.trivial ℂ PUnit.{1} ℂ)))
    (ρ : Representation ℂ C V) (hρ : ∀ v, Continuous fun c ↦ ρ c v)
    (v : V) (hv : v ≠ 0) :
    ∃ f : (smoothLocallyFinitePart IK (coind i ρ)).toSubmodule, f.val.val 1 ≠ 0 := by
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  let Q (c : C) := q (i c⁻¹)
  let g (c : C) := (inner ℂ v (ρ c v)).re
  have hQ : Continuous Q := hq.comp (hi.comp continuous_inv)
  have hg : Continuous g := Complex.continuous_re.comp (continuous_const.inner (hρ v))
  have hQ₁ : Q 1 = 1 := by simp [Q, hq₁]
  have hQg (c : C) (hc : c ≠ 1) : Q c < 1 :=
    hpeak c⁻¹ (fun h ↦ hc (inv_eq_one.mp h))
  have hg₁ : 0 < g 1 := by
    change 0 < (inner ℂ v (ρ 1 v)).re
    rw [map_one, Module.End.one_apply]
    exact (re_inner_self_pos (𝕜 := ℂ)).mpr hv
  obtain ⟨n, hn⟩ := exists_integral_pow_mul_pos_of_peak μ 1 Q g hQ hg
    (fun c ↦ hq₀ (i c⁻¹)) hQ₁ hQg hg₁
  let w := trivialCoinducedScalar ((fun k ↦ (q k : ℂ))^n)
  have hw : w ∈ smoothLocallyFinitePart IK
      (coind (1 : PUnit.{1} →* K) (Representation.trivial ℂ PUnit.{1} ℂ)) :=
    pow_mem_smoothLocallyFinitePart_trivialCoinduced hqsm n
  obtain ⟨S, hwS, hS, hs⟩ := hw
  let : AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ)
    (M := coindV (1 : PUnit.{1} →* K) (Representation.trivial ℂ PUnit.{1} ℂ)) S.toSubmodule
  let u : S.toSubmodule := ⟨w, hwS⟩
  let τ := S.toRepresentation
  let ℓ : S.toSubmodule →ₗ[ℂ] ℂ := (LinearMap.proj (1 : K)).comp
    ((coindV (1 : PUnit.{1} →* K) (Representation.trivial ℂ PUnit.{1} ℂ)).subtype.comp
      S.toSubmodule.subtype)
  let a (x : S.toSubmodule) (c : C) : V := ℓ (τ (i c⁻¹) x) • ρ c v
  have ha (x : S.toSubmodule) : Continuous (a x) :=
    ((contMDiff_linearMap_finite_orbit hS τ hs ℓ x).continuous.comp
      (hi.comp continuous_inv)).smul (hρ v)
  have hai (x : S.toSubmodule) : Integrable (a x) μ :=
    (ha x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let B : S.toSubmodule →ₗ[ℂ] V :=
    { toFun := fun x ↦ ∫ c, a x c ∂μ
      map_add' := fun x y ↦ by
        change (∫ c, a (x+y) c ∂μ) = (∫ c, a x c ∂μ) + ∫ c, a y c ∂μ
        rw [← integral_add (hai x) (hai y)]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun c ↦ by simp [a, add_smul]
      map_smul' := fun z x ↦ by
        change (∫ c, a (z • x) c ∂μ) = z • ∫ c, a x c ∂μ
        rw [← integral_smul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun c ↦ by simp [a, mul_smul] }
  let j : IntertwiningMap (τ.comp i) ρ :=
    ⟨B, fun c ↦ by
      ext x
      let D : V →L[ℂ] V := (ρ c).toContinuousLinearMap
      have hshift (t : C) : a (τ (i c) x) (c * t) = D (a x t) := by
        change ℓ (τ (i (c * t)⁻¹) (τ (i c) x)) • ρ (c * t) v =
          ρ c (ℓ (τ (i t⁻¹) x) • ρ t v)
        have hct : (c * t)⁻¹ * c = t⁻¹ := by simp [mul_inv_rev, mul_assoc]
        rw [← Module.End.mul_apply, ← map_mul, ← map_mul, hct, map_smul,
          map_mul, Module.End.mul_apply]
      change (∫ t, a (τ (i c) x) t ∂μ) = D (∫ t, a x t ∂μ)
      rw [← integral_mul_left_eq_self (a (τ (i c) x)) c,
        ← D.integral_comp_comm (hai x)]
      exact integral_congr_ae (Filter.Eventually.of_forall hshift)⟩
  have hu (c : C) : ℓ (τ (i c⁻¹) u) = (Q c : ℂ)^n := by
    change ((fun k ↦ (q k : ℂ))^n) (1 * i c⁻¹) = _
    rw [one_mul, Pi.pow_apply]
  have hp : 0 < (inner ℂ v (B u)).re := by
    let D : V →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
    change 0 < D (∫ c, a u c ∂μ)
    rw [← D.integral_comp_comm (hai u)]
    convert hn using 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun c ↦ by
      change (inner ℂ v (ℓ (τ (i c⁻¹) u) • ρ c v)).re = (Q c)^n * g c
      rw [hu, inner_smul_right, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  let J : τ.IntertwiningMap (coind i ρ) :=
    (coinducedIntertwiningEquiv (U := S.toSubmodule) i τ ρ).symm j
  let f : (smoothLocallyFinitePart IK (coind i ρ)).toSubmodule :=
    ⟨J u, ⟨J.range, ⟨u, rfl⟩, isSmoothFiniteRepresentation_intertwiningMap_range hS hs J⟩⟩
  have hf : f.val.val 1 = B u := by
    change B (τ 1 u) = B u
    rw [map_one, Module.End.one_apply]
  refine ⟨f, fun hz ↦ ?_⟩
  rw [hf] at hz
  rw [hz, inner_zero_right, Complex.zero_re] at hp
  exact (lt_irrefl 0) hp

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialPower
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The radial differential of the Lie exponential -/

noncomputable section

open scoped ContDiff Manifold Topology
open Filter

namespace Langlands.RealCoveringGroups

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]

local notation "𝔤" => GroupLieAlgebra I G
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IE" => 𝓘(ℝ, E)
local notation "IR2" => 𝓘(ℝ, ℝ × ℝ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
private theorem continuousAt_left_translated_exp_tangent (X Y : 𝔤) :
    ContinuousAt (fun s : ℝ ↦
      (mfderiv IR I (fun t : ℝ ↦ lieGroupExp (I := I) (-(s • X)) *
        lieGroupExp (I := I) (s • X + t • Y)) 0 (1 : ℝ) : E)) 0 := by
  let g (u : ℝ × ℝ) := lieGroupExp (I := I) (-(u.1 • X)) *
    lieGroupExp (I := I) (u.1 • X + u.2 • Y)
  let F (u : ℝ × ℝ) := extChartAt I (1 : G) (g u)
  let L : (ℝ × ℝ) →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight X
  let M : (ℝ × ℝ) →L[ℝ] E := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Y
  have hExp := contMDiff_lieGroupExp (I := I) (G := G)
  have hg : ContMDiff IR2 I ∞ g :=
    (hExp.comp (-L).contMDiff).mul (hExp.comp (L + M).contMDiff)
  have hg0 (s : ℝ) : g (s, 0) = 1 := by
    simp only [g, zero_smul, add_zero, lieGroupExp_neg, inv_mul_cancel]
  have hchart (s : ℝ) : ContMDiffAt I IE ∞ (extChartAt I (1 : G)) (g (s, 0)) := by
    rw [hg0]
    exact contMDiffAt_extChartAt
  have hF (s : ℝ) : ContDiffAt ℝ ∞ F (s, 0) :=
    ((hchart s).comp (s, 0) hg.contMDiffAt).contDiffAt
  let V (s : ℝ) : E := mfderiv IR I (fun t : ℝ ↦ g (s, t)) 0 (1 : ℝ)
  have hV (s : ℝ) : fderiv ℝ F (s, 0) (0, 1) = V s := by
    let j (t : ℝ) : ℝ × ℝ := (s, t)
    have hj : HasDerivAt j (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))
    have hj0 : j 0 = (s, 0) := rfl
    have hFd : HasFDerivAt F (fderiv ℝ F (s, 0)) (j 0) := by
      rw [hj0]
      exact ((hF s).differentiableAt (by simp)).hasFDerivAt
    have h := hFd.comp_hasDerivAt 0 hj
    have hgc : MDifferentiableAt IR I (fun t : ℝ ↦ g (s, t)) 0 :=
      (hg.mdifferentiableAt (x := j 0) (by simp)).comp 0 hj.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    have hchart₁ : ContMDiffAt I IE ∞ (extChartAt I (1 : G)) 1 :=
      contMDiffAt_extChartAt
    have hcg := mfderiv_comp_apply_of_eq (0 : ℝ)
      (hchart₁.mdifferentiableAt (by simp)) hgc (hg0 s) (1 : ℝ)
    rw [mfderiv_extChartAt_self] at hcg
    have hv : @Eq E (mfderiv IR IE (F ∘ j) 0 (1 : ℝ)) (V s) := hcg
    have hd' : @Eq E (mfderiv IR IE (F ∘ j) 0 (1 : ℝ)) (fderiv ℝ F (s, 0) (0, 1)) := by
      rw [mfderiv_eq_fderiv]
      exact h.deriv
    exact hd'.symm.trans hv
  have hc := (hF 0).continuousAt_fderiv (by simp)
  have hs : Continuous (fun s : ℝ ↦ (s, (0 : ℝ))) := continuous_id.prodMk continuous_const
  have hfd : ContinuousAt (fun s : ℝ ↦ fderiv ℝ F (s, 0)) 0 :=
    ContinuousAt.comp (f := fun s : ℝ ↦ (s, (0 : ℝ))) hc hs.continuousAt
  have hfd' : ContinuousAt (fun s : ℝ ↦ fderiv ℝ F (s, 0) (0, 1)) 0 :=
    hfd.clm_apply continuousAt_const
  rwa [funext hV] at hfd'

set_option backward.isDefEq.respectTransparency false in
private theorem mfderiv_exp_variation_rescale (X Y : 𝔤) (s c : ℝ) :
    @Eq E (mfderiv IR I (fun t : ℝ ↦ lieGroupExp (I := I) (-(s • X)) *
      lieGroupExp (I := I) (s • X + (t * c) • Y)) 0 (1 : ℝ))
      (c • mfderiv IR I (fun t : ℝ ↦ lieGroupExp (I := I) (-(s • X)) *
        lieGroupExp (I := I) (s • X + t • Y)) 0 (1 : ℝ)) := by
  let F (t : ℝ) := lieGroupExp (I := I) (-(s • X)) *
    lieGroupExp (I := I) (s • X + t • Y)
  let T : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ Y
  have hF : ContMDiff IR I ∞ F := by
    have harg : ContMDiff IR IE ∞ (fun t : ℝ ↦ (fun v w : E ↦ v + w) (s • X) (T t)) :=
      contMDiff_const.add T.contMDiff
    exact contMDiff_const.mul (contMDiff_lieGroupExp.comp harg)
  have hc : HasMFDerivAt IR IR (fun t : ℝ ↦ t * c) 0 (c • ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (0 : ℝ)).mul_const c).hasMFDerivAt
  have hd := congrArg (fun L : ℝ →L[ℝ] E ↦ L (1 : ℝ))
    ((hF.mdifferentiableAt (x := (0 : ℝ) * c) (by simp)).hasMFDerivAt.comp 0 hc).mfderiv
  change @Eq E (mfderiv IR I (fun t : ℝ ↦ F (t * c)) 0 (1 : ℝ))
    (mfderiv IR I F ((0 : ℝ) * c) (c • (1 : ℝ))) at hd
  rw [zero_mul] at hd
  exact hd.trans ((mfderiv IR I F 0).map_smul c (1 : ℝ))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Pairing the left-translated differential of the exponential at a
vector with that vector gives the original pairing, for every adjoint-
invariant bilinear form.

Blueprint: unitary_shimura.radial_lie_exponential_differential
-/
theorem pairing_mfderiv_left_translate_lieGroupExp
    (B : LinearMap.BilinForm ℝ 𝔤)
    (hB : ∀ g : G, ∀ X Y : 𝔤,
      B (LieGroups.lieAdjoint (I := I) g X) (LieGroups.lieAdjoint (I := I) g Y) = B X Y)
    (X Y : 𝔤) :
    B X (mfderiv IR I (fun t : ℝ ↦ lieGroupExp (I := I) (-X) *
      lieGroupExp (I := I) (X + t • Y)) 0 (1 : ℝ)) = B X Y := by
  let C (s t : ℝ) := lieGroupExp (I := I) (-(s • X)) *
    lieGroupExp (I := I) (s • X + t • Y)
  let V (s : ℝ) : E := mfderiv IR I (C s) 0 (1 : ℝ)
  have hV : ContinuousAt V 0 := continuousAt_left_translated_exp_tangent X Y
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : B X (V 1) = B X (V (ε n)) := by
    let s := ε n
    let m := n + 1
    have hs : (m : ℝ) * s = 1 := by
      change ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1
      rw [Nat.cast_succ]
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    let g := lieGroupExp (I := I) (s • X)
    let q (t : ℝ) := lieGroupExp (I := I) (s • (X + t • Y))
    have hq : ContMDiff IR I ∞ q := by
      let T : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ Y
      have hsum : ContMDiff IR IE ∞ (fun t : ℝ ↦ (fun v w : E ↦ v + w) X (T t)) :=
        contMDiff_const.add T.contMDiff
      have harg : ContMDiff IR IE ∞
          (fun t : ℝ ↦ (s • ContinuousLinearMap.id ℝ E) ((fun v w : E ↦ v + w) X (T t))) :=
        (s • ContinuousLinearMap.id ℝ E).contMDiff.comp hsum
      exact contMDiff_lieGroupExp.comp harg
    have hq0 : q 0 = g := by simp [q, g]
    have hgInv : g⁻¹ = lieGroupExp (I := I) ((-s) • X) := by
      rw [neg_smul, lieGroupExp_neg]
    have hfix : LieGroups.lieAdjoint (I := I) g⁻¹ X = X := by
      rw [hgInv]
      exact lieAdjoint_lieGroupExp_smul_self X (-s)
    have hqpow (t : ℝ) : q t ^ m = lieGroupExp (I := I) (X + t • Y) := by
      change (lieGroupExp (I := I) (s • (X + t • Y))) ^ m = _
      rw [← lieGroupExp_natCast_smul, smul_smul, hs, one_smul]
    have hgpow : g ^ m = lieGroupExp (I := I) X := by
      have h := hqpow 0
      rwa [hq0, zero_smul, add_zero] at h
    have hleft : (fun t : ℝ ↦ (g ^ m)⁻¹ * q t ^ m) = C 1 := by
      funext t
      rw [hgpow, hqpow, ← lieGroupExp_neg]
      simp only [C, one_smul]
    have hright : (fun t : ℝ ↦ g⁻¹ * q t) = fun t ↦ C s (t * s) := by
      funext t
      rw [hgInv]
      simp only [C, q, neg_smul, smul_add, smul_smul, mul_comm s t]
    have hpow := pairing_mfderiv_left_translate_pow B hB q hq g hq0 X hfix m
    rw [hleft, hright] at hpow
    have hscale : @Eq E (mfderiv IR I (fun t : ℝ ↦ C s (t * s)) 0 (1 : ℝ)) (s • V s) :=
      mfderiv_exp_variation_rescale X Y s s
    change B X (V 1) = (m : ℝ) * B X (mfderiv IR I (fun t : ℝ ↦ C s (t * s)) 0 (1 : ℝ)) at hpow
    rw [hscale, map_smul, smul_eq_mul, ← mul_assoc, hs, one_mul] at hpow
    exact hpow
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let BX : E →ₗ[ℝ] ℝ := B X
  have hBX : Continuous BX := BX.continuous_of_finiteDimensional
  have ht : Tendsto (fun n ↦ B X (V (ε n))) atTop (𝓝 (B X (V 0))) :=
    (hBX.continuousAt.comp hV).tendsto.comp hε
  have hc : (fun n ↦ B X (V (ε n))) = fun _ : ℕ ↦ B X (V 1) := funext fun n ↦ (he n).symm
  rw [hc] at ht
  have hlim : B X (V 1) = B X (V 0) := tendsto_nhds_unique tendsto_const_nhds ht
  have h0 : C 0 = fun t : ℝ ↦ lieGroupExp (I := I) (t • Y) := by
    funext t
    simp only [C, zero_smul, neg_zero, lieGroupExp_zero, one_mul, zero_add]
  have hV0 : @Eq E (V 0) Y := by
    change @Eq E (mfderiv IR I (C 0) 0 (1 : ℝ)) Y
    rw [h0]
    exact mfderiv_lieGroupExp_smul_zero Y
  have h1 : C 1 = fun t : ℝ ↦ lieGroupExp (I := I) (-X) * lieGroupExp (I := I) (X + t • Y) := by
    funext t
    simp only [C, one_smul ℝ X]
  rw [hV0] at hlim
  change B X (mfderiv IR I (C 1) 0 (1 : ℝ)) = B X Y at hlim
  rwa [h1] at hlim

end Langlands.RealCoveringGroups

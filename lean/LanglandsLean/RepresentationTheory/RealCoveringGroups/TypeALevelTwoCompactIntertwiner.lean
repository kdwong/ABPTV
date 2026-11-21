import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactRankOneIntegral
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeARealCompactRankOneIntertwiner
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeARankOneLevelTwoKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum

/-! # The compact rank-one integral on spherical level-two multiplicities -/

noncomputable section

open MeasureTheory Module Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- A half-turn-invariant coefficient of a periodic rotation of level at most
two has the normalized sine integral determined by its two indicated values.

Blueprint: unitary_shimura.type_a_level_two_compact_intertwiner
-/
theorem realSineKernel_normalized_integral_of_periodicLevelTwo
    {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [LieGroup I ∞ K] [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t) (hperiod : r (2 * Real.pi) = 1)
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (ℓ : V →ₗ[ℂ] ℂ) (hπ : ∀ v : V, ℓ (μ (r Real.pi) v) = ℓ v)
    (v : V) {ν : ℝ} (hν : 0 < ν) :
    (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (ν - 1) : ℝ) : ℂ))⁻¹ *
        (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (ν - 1) : ℝ) : ℂ) * ℓ (μ (r t) v)) =
      (ℓ v + (ν : ℂ) * ℓ (μ (r (Real.pi / 2)) v)) / (1 + (ν : ℂ)) := by
  let e (k t : ℝ) : ℂ := Complex.exp (((k * t : ℝ) : ℂ) * Complex.I)
  let U : Submodule ℂ (ℝ → ℂ) :=
    { carrier := {F | ∃ a b c : ℂ, ∀ t, F t = a + e 2 t * b + e (-2) t * c}
      zero_mem' := ⟨0, 0, 0, fun _ ↦ by simp⟩
      add_mem' := fun ⟨a, b, c, hf⟩ ⟨a', b', c', hg⟩ ↦
        ⟨a + a', b + b', c + c', fun t ↦ by
          rw [Pi.add_apply, hf, hg]
          ring⟩
      smul_mem' := fun d _ ⟨a, b, c, hf⟩ ↦ ⟨d * a, d * b, d * c, fun t ↦ by
        rw [Pi.smul_apply, hf, smul_eq_mul]
        ring⟩ }
  let L : V →ₗ[ℂ] (ℝ → ℂ) :=
    { toFun := fun w t ↦ ℓ (μ (r t) w)
      map_add' := fun w w' ↦ funext fun _ ↦ by simp
      map_smul' := fun d w ↦ funext fun _ ↦ by simp }
  let D := finiteRepresentationDifferential hV μ hμ (rootCompactGenerator r h0)
  let A := imaginaryFiniteRepresentationDifferential hV μ hμ (rootCompactGenerator r h0)
  have hspan : (⨆ z : ℂ, D.eigenspace z) = ⊤ :=
    iSup_eigenspace_finiteRepresentationDifferential_eq_top_of_period hV μ hμ r hr h0 hadd
      (2 * Real.pi) (by positivity) hperiod
  have hle : (⨆ z : ℂ, D.eigenspace z) ≤ U.comap L := by
    apply iSup_le
    intro z w hw
    change ∃ a b c : ℂ, ∀ t, ℓ (μ (r t) w) = a + e 2 t * b + e (-2) t * c
    by_cases hw0 : w = 0
    · subst w
      exact ⟨0, 0, 0, fun _ ↦ by simp⟩
    have hD := Module.End.mem_eigenspace_iff.mp hw
    have hAz : A.HasEigenvalue (Complex.I * z) := by
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := w)
      exact ⟨Module.End.mem_eigenspace_iff.mpr (by
        change Complex.I • D w = (Complex.I * z) • w
        rw [hD, smul_smul]), hw0⟩
    obtain ⟨m, hm⟩ := two_pi_period_imaginary_eigenvalue hV μ hμ r hr h0 hadd hperiod _ hAz
    have hb := hlevel _ hAz
    rw [hm, Complex.norm_intCast] at hb
    have hb' : |m| ≤ 2 := by exact_mod_cast hb
    have hz : z = -Complex.I * (m : ℂ) := by
      rw [← hm, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    have horbit (t : ℝ) : μ (r t) w = e (-(m : ℝ)) t • w := by
      rw [oneParameter_apply_of_eigenvector hV μ hμ r hr h0 hadd w z hD t]
      congr 2
      rw [hz]
      push_cast
      ring
    by_cases hmEven : Even m
    · have hcases : m = -2 ∨ m = 0 ∨ m = 2 := by
        rw [abs_le] at hb'
        obtain ⟨j, hj⟩ := hmEven
        omega
      rcases hcases with rfl | rfl | rfl
      · refine ⟨0, ℓ w, 0, fun t ↦ ?_⟩
        rw [horbit, map_smul]
        norm_num [smul_eq_mul]
      · refine ⟨ℓ w, 0, 0, fun t ↦ ?_⟩
        rw [horbit]
        simp [e]
      · refine ⟨0, 0, ℓ w, fun t ↦ ?_⟩
        rw [horbit, map_smul]
        norm_num [smul_eq_mul]
    · have hneg : μ (r Real.pi) w = -w := by
        rw [horbit]
        have hcoe : (↑((-(m : ℝ)) * Real.pi) : ℂ) * Complex.I =
            (m : ℂ) * (-(Real.pi * Complex.I)) := by push_cast; ring
        dsimp only [e]
        rw [hcoe, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num [neg_one_zpow_eq_ite, hmEven]
      have hn := hπ w
      rw [hneg, map_neg] at hn
      have hzero : ℓ w = 0 := by linear_combination -(1 / 2 : ℂ) * hn
      exact ⟨0, 0, 0, fun t ↦ by simp [horbit, hzero]⟩
  rw [hspan] at hle
  obtain ⟨a, b, c, hc⟩ : L v ∈ U := hle (Submodule.mem_top (R := ℂ) (x := v))
  have he := realSineKernel_normalized_integral_of_levelTwo hν (L v) a b c hc
  simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, h0, map_one, Module.End.one_apply] using he

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on the compact multiplicity space gives the rational
formula for each normalized real sine operator.

Blueprint: unitary_shimura.type_a_level_two_compact_intertwiner
-/
theorem compact_realSineKernel_normalized_comp_eval_of_levelTwo
    {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [LieGroup I ∞ K] [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (C : Subgroup K) (r : ℝ → K)
    (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t) (hperiod : r (2 * Real.pi) = 1)
    (hpi : r Real.pi ∈ C) (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    {ν : ℝ} (hν : 0 < ν) :
    let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K)
      C.subtype (Representation.trivial ℂ C ℂ)
    ∀ T : P.toRepresentation.IntertwiningMap P.toRepresentation,
      (∀ (g : P.toSubmodule) (u : K), (T g).val.val u =
        ∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (ν - 1) : ℝ) : ℂ) * g.val.val (r t * u)) →
      ∀ (f : μ.IntertwiningMap P.toRepresentation) (v : V),
        (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (ν - 1) : ℝ) : ℂ))⁻¹ *
          (T (f v)).val.val 1 =
        ((f v).val.val 1 + (ν : ℂ) * (f v).val.val (r (Real.pi / 2))) / (1 + (ν : ℂ)) := by
  intro P T hT f v
  let ℓ : V →ₗ[ℂ] ℂ :=
    { toFun := fun w ↦ (f w).val.val 1
      map_add' := fun a b ↦ congrArg (fun g : P.toSubmodule ↦ g.val.val 1) (map_add f a b)
      map_smul' := fun a w ↦ congrArg (fun g : P.toSubmodule ↦ g.val.val 1) (map_smul f a w) }
  have hell (w : V) (k : K) : ℓ (μ k w) = (f w).val.val k := by
    have he := congrArg (fun g : P.toSubmodule ↦ g.val.val 1)
      (f.isIntertwining μ P.toRepresentation k w)
    change ℓ (μ k w) = (f w).val.val (1 * k) at he
    simpa only [one_mul] using he
  have hfix (w : V) : ℓ (μ (r Real.pi) w) = ℓ w := by
    rw [hell]
    have he := (f w).val.property (⟨r Real.pi, hpi⟩ : C) 1
    change (f w).val.val (r Real.pi * 1) = ℓ w at he
    simpa only [mul_one] using he
  have he := realSineKernel_normalized_integral_of_periodicLevelTwo
    I r hr h0 hadd hperiod hV μ hμ hlevel ℓ hfix v hν
  rw [hT]
  simp only [hell, mul_one] at he ⊢
  exact he

private theorem finite_complex_endomorphism_bijective_of_trivial_kernel
    {W : Type*} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (L : Module.End ℂ W) (hL : ∀ w, L w = 0 → w = 0) : Function.Bijective L := by
  have hinj : Function.Injective L := by
    intro x y hxy
    exact sub_eq_zero.mp (hL (x - y) (by rw [map_sub, hxy, sub_self]))
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- A compact kernel is bijective on a spherical compact multiplicity
space when its coefficients are nonzero at all its even weights.

Blueprint: unitary_shimura.type_a_compact_rank_one_bijection
-/
theorem compact_kernel_bijective_of_evenRotationWeights
    {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [LieGroup I ∞ K] [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (C : Subgroup K) (r : ℝ → K)
    (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t)
    (hperiod : r (2 * Real.pi) = 1) (hpi : r Real.pi ∈ C)
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (kernel : ℝ → ℂ)
    (hcoeff : ∀ m : ℤ, Even m → (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator r h0)).HasEigenvalue (m : ℂ) →
      (∫ t in (0 : ℝ)..Real.pi, kernel t *
        Complex.exp ((↑(-(m : ℝ) * t) : ℂ) * Complex.I)) ≠ 0) :
    let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K)
      C.subtype (Representation.trivial ℂ C ℂ)
    ∀ T : P.toRepresentation.IntertwiningMap P.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val u =
        ∫ t in (0 : ℝ)..Real.pi, kernel t * f.val.val (r t * u)) →
      Function.Bijective (fun f : μ.IntertwiningMap P.toRepresentation ↦ T.comp f) := by
  classical
  intro P T hT
  let τ := P.toRepresentation
  let F : (μ.IntertwiningMap τ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ) :=
    { toFun := fun f ↦ {
        toFun := fun v ↦ (f v).val.val 1
        map_add' := fun a b ↦ congrArg (fun w : P.toSubmodule ↦ w.val.val 1) (map_add f a b)
        map_smul' := fun a v ↦ congrArg (fun w : P.toSubmodule ↦ w.val.val 1) (map_smul f a v) }
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hval (f : μ.IntertwiningMap τ) (v : V) (k : K) :
      F f (μ k v) = (f v).val.val k := by
    have he := congrArg (fun w : P.toSubmodule ↦ w.val.val 1) (f.isIntertwining μ τ k v)
    change F f (μ k v) = (f v).val.val (1 * k) at he
    simpa only [one_mul] using he
  have hF : Function.Injective F := by
    intro f g h
    apply DFunLike.ext
    intro v
    apply Subtype.ext
    apply Subtype.ext
    funext k
    rw [← hval f, ← hval g, h]
  let := hV
  let : Module.Finite ℂ (μ.IntertwiningMap τ) := Module.Finite.of_injective F hF
  let L : Module.End ℂ (μ.IntertwiningMap τ) := IntertwiningMap.llcomp μ τ τ T
  have hzero (f : μ.IntertwiningMap τ) (hf : L f = 0) : f = 0 := by
    have hfzero (v : V) : (T (f v)).val.val (1 : K) = 0 :=
      congrArg (fun g : μ.IntertwiningMap τ ↦ (g v).val.val 1) hf
    have hfix (v : V) : F f (μ (r Real.pi) v) = F f v := by
      rw [hval]
      have h := (f v).val.property (⟨r Real.pi, hpi⟩ : C) 1
      change (f v).val.val (r Real.pi * 1) = F f v at h
      simpa only [mul_one] using h
    have hint (v : V) (k : ℝ) (hv : ∀ t : ℝ, μ (r t) v =
        Complex.exp ((↑(k * t) : ℂ) * Complex.I) • v) :
        (T (f v)).val.val (1 : K) =
          (∫ t in (0 : ℝ)..Real.pi, kernel t *
            Complex.exp ((↑(k * t) : ℂ) * Complex.I)) * F f v := by
      rw [hT, ← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      intro t _
      change kernel t * (f v).val.val (r t * 1) =
        kernel t * Complex.exp ((↑(k * t) : ℂ) * Complex.I) * F f v
      rw [mul_one, ← hval f v, hv, map_smul, smul_eq_mul, mul_assoc]
    let D := finiteRepresentationDifferential hV μ hμ (rootCompactGenerator r h0)
    let A := imaginaryFiniteRepresentationDifferential hV μ hμ (rootCompactGenerator r h0)
    have hspan : (⨆ z : ℂ, D.eigenspace z) = ⊤ :=
      iSup_eigenspace_finiteRepresentationDifferential_eq_top_of_period hV μ hμ r hr h0 hadd
        (2 * Real.pi) (by positivity) hperiod
    have hker : (⨆ z : ℂ, D.eigenspace z) ≤ LinearMap.ker (F f) := by
      apply iSup_le
      intro z v hz
      rw [LinearMap.mem_ker]
      by_cases hv₀ : v = 0
      · rw [hv₀, map_zero]
      have hD := Module.End.mem_eigenspace_iff.mp hz
      have hAz : A.HasEigenvalue (Complex.I * z) := by
        apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
        exact ⟨Module.End.mem_eigenspace_iff.mpr (by
          change Complex.I • D v = (Complex.I * z) • v
          rw [hD, smul_smul]), hv₀⟩
      obtain ⟨m, hm⟩ := two_pi_period_imaginary_eigenvalue hV μ hμ r hr h0 hadd hperiod _ hAz
      have hz' : z = -Complex.I * (m : ℂ) := by
        rw [← hm, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      have horbit (t : ℝ) : μ (r t) v =
          Complex.exp ((↑((-(m : ℝ)) * t) : ℂ) * Complex.I) • v := by
        rw [oneParameter_apply_of_eigenvector hV μ hμ r hr h0 hadd v z hD t]
        congr 2
        rw [hz']
        push_cast
        ring
      by_cases hmEven : Even m
      · have he := hint v (-(m : ℝ)) horbit
        rw [hfzero] at he
        exact (mul_eq_zero.mp he.symm).resolve_left (hcoeff m hmEven (hm ▸ hAz))
      · have hπ : μ (r Real.pi) v = -v := by
          rw [horbit]
          have hcoe : (↑((-(m : ℝ)) * Real.pi) : ℂ) * Complex.I =
              (m : ℂ) * (-(Real.pi * Complex.I)) := by push_cast; ring
          rw [hcoe, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
          norm_num [neg_one_zpow_eq_ite, hmEven]
        have he := hfix v
        rw [hπ, map_neg] at he
        linear_combination -he / 2
    have hFzero : F f = 0 := by
      apply LinearMap.ext
      intro v
      rw [LinearMap.zero_apply]
      exact hker (by rw [hspan]; exact Submodule.mem_top)
    exact hF (hFzero.trans (map_zero F).symm)
  change Function.Bijective L
  let : AddCommGroup (μ.IntertwiningMap τ) := Module.addCommMonoidToAddCommGroup ℂ
  exact finite_complex_endomorphism_bijective_of_trivial_kernel (W := μ.IntertwiningMap τ) L hzero

set_option backward.isDefEq.respectTransparency false in
/-- A compact kernel with nonzero coefficients at weights zero and ±two
induces a bijection of spherical level-two multiplicity spaces. -/
theorem compact_kernel_bijective_on_level_two
    {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [LieGroup I ∞ K] [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (C : Subgroup K) (r : ℝ → K)
    (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t)
    (hperiod : r (2 * Real.pi) = 1) (hpi : r Real.pi ∈ C)
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (kernel : ℝ → ℂ)
    (hcoeff : ∀ k : ℝ, k = 0 ∨ k = 2 ∨ k = -2 →
      (∫ t in (0 : ℝ)..Real.pi, kernel t * Complex.exp ((↑(k * t) : ℂ) * Complex.I)) ≠ 0) :
    let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K)
      C.subtype (Representation.trivial ℂ C ℂ)
    ∀ T : P.toRepresentation.IntertwiningMap P.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val u =
        ∫ t in (0 : ℝ)..Real.pi, kernel t * f.val.val (r t * u)) →
      Function.Bijective (fun f : μ.IntertwiningMap P.toRepresentation ↦ T.comp f) := by
  apply compact_kernel_bijective_of_evenRotationWeights I C r hr h0 hadd hperiod hpi hV μ hμ kernel
  intro m hmEven hm
  have hb := hlevel _ hm
  rw [Complex.norm_intCast] at hb
  have hb' : |m| ≤ 2 := by exact_mod_cast hb
  have hcases : m = -2 ∨ m = 0 ∨ m = 2 := by
    rw [abs_le] at hb'
    obtain ⟨j, hj⟩ := hmEven
    omega
  apply hcoeff
  rcases hcases with hm' | hm' | hm'
  · right; left; norm_num [hm']
  · left; norm_num [hm']
  · right; right; norm_num [hm']

set_option backward.isDefEq.respectTransparency false in
/-- At a positive odd parameter greater than one, the compact rank-one
integral induces an automorphism of each spherical level-two compact
multiplicity space.

Blueprint: unitary_shimura.type_a_level_two_compact_intertwiner
-/
theorem exists_compact_evenSineKernel_intertwiner_bijective_on_level_two
    {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [LieGroup I ∞ K] [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (C : Subgroup K) (r : ℝ → K)
    (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t)
    (hperiod : r (2 * Real.pi) = 1) (hpi : r Real.pi ∈ C)
    (hconj : ∀ m : C,
      (∀ t : ℝ, r t * (m : K) = (m : K) * r t) ∨
      (∀ t : ℝ, r t * (m : K) = (m : K) * r (-t)))
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (n : ℕ) (hn : n ≠ 0) :
    let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K)
      C.subtype (Representation.trivial ℂ C ℂ)
    ∃ T : P.toRepresentation.IntertwiningMap P.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val u =
        ∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) * f.val.val (r t * u)) ∧
      Function.Bijective (fun f : μ.IntertwiningMap P.toRepresentation ↦ T.comp f) := by
  intro P
  obtain ⟨T, hT, _, hM⟩ := exists_compact_evenSineKernel_intertwiner I C r hr.continuous
    hadd hpi hconj n
  refine ⟨T, hT, compact_kernel_bijective_on_level_two I C r hr h0 hadd hperiod hpi
    hV μ hμ hlevel (fun t ↦ (Real.sin t : ℂ) ^ (2 * n)) ?_ T hT⟩
  intro k hk
  rcases hk with rfl | hk
  · simpa using hM
  · rw [evenSineKernel_weight_two_integrals n k hk]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (by exact_mod_cast hn)
      (by exact_mod_cast Nat.succ_ne_zero n))) hM

set_option backward.isDefEq.respectTransparency false in
/-- The positive real sine integral induces a bijection on the spherical
level-two compact multiplicities whenever the coroot value differs from one.

Blueprint: unitary_shimura.type_a_level_two_compact_intertwiner
-/
theorem exists_compact_realSineKernel_intertwiner_bijective_on_level_two
    {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [LieGroup I ∞ K] [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (C : Subgroup K) (r : ℝ → K)
    (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t)
    (hperiod : r (2 * Real.pi) = 1) (hpi : r Real.pi ∈ C)
    (hconj : ∀ m : C,
      (∀ t : ℝ, r t * (m : K) = (m : K) * r t) ∨
      (∀ t : ℝ, r t * (m : K) = (m : K) * r (-t)))
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    {ν : ℝ} (hν : 0 < ν) (hne : ν ≠ 1) :
    let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K)
      C.subtype (Representation.trivial ℂ C ℂ)
    let w (t : ℝ) : ℂ := (Real.sin t ^ (ν - 1) : ℝ)
    ∃ T : P.toRepresentation.IntertwiningMap P.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val u =
        ∫ t in (0 : ℝ)..Real.pi, w t * f.val.val (r t * u)) ∧
      Function.Bijective (fun f : μ.IntertwiningMap P.toRepresentation ↦ T.comp f) := by
  intro P w
  obtain ⟨T, hT, _, hM⟩ := exists_compact_realSineKernel_intertwiner I C r hr.continuous
    hadd hpi hconj hν
  refine ⟨T, hT, compact_kernel_bijective_on_level_two I C r hr h0 hadd hperiod hpi
    hV μ hμ hlevel w ?_ T hT⟩
  intro k hk
  rcases hk with rfl | hk
  · simpa [w] using hM
  · change (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (ν - 1) : ℝ) : ℂ) *
      Complex.exp ((↑(k * t) : ℂ) * Complex.I)) ≠ 0
    rw [realSineKernel_weight_two_integrals hν hk]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (div_ne_zero (sub_ne_zero.mpr hne.symm) (by linarith))) hM

end Langlands.RealCoveringGroups

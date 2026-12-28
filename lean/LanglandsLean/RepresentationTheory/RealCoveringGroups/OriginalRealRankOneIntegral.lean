import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactConvolutionFiniteVectors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneMultiplicityScalars
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.SphericalInducingNormalization
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-!
# The normalized real rank-one integral on the original principal series

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The literal compact restriction equivalences transport the normalized
integral to the original normalized principal series, retaining its
inducing representation and original function spaces. This constructs
the compact intertwiner and proves its normalization. Intertwining the
full Lie algebra is a separate assertion.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

/-!
## The normalized pseudospherical rank-one integral at every positive real parameter

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The operator acts on the existing smooth compact-finite coinduced representation.
Signed conjugation by the actual Cartan subgroup proves its inducing covariance.
Its normalizing scalar is the centered sine moment on the original inducing space.
-/

section

open MeasureTheory Real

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

end

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- At every positive real parameter the normalized compact rank-one integral acts between
the original normalized principal series and is the identity on its compact extension.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem exists_original_normalized_real_rankOne_compact_integral
    {EG EB EK G A M W : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W] [CompleteSpace W]
    (B K : Subgroup G)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (δ : Representation ℂ M W) (μ₀ : Representation ℂ K W)
    (hlogM : logA.comp (K.subtype.subgroupComap B) = 1)
    (hres : δ.comp (m.comp (K.subtype.subgroupComap B)) =
      μ₀.comp (B.comap K.subtype).subtype)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (roots : Finset (A →ₗ[ℝ] ℝ))
    (r : ℝ → K) (hr : Continuous r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t) (hπ : r Real.pi ∈ B.comap K.subtype)
    (hconj : ∀ x : B.comap K.subtype,
      (∀ t : ℝ, r t * (x : K) = (x : K) * r t) ∨
      (∀ t : ℝ, r t * (x : K) = (x : K) * r (-t)))
    {κ s : ℝ} (hs : 0 < s) (hκ : |κ| < 1)
    (hweights : ∀ v : W, ∃ v₁ v₂ : W, v = v₁ + v₂ ∧
      (∀ t : ℝ, μ₀ (r t) v₁ =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • v₁) ∧
      ∀ t : ℝ, μ₀ (r t) v₂ =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • v₂)
    (ν η : A →ₗ[ℝ] ℂ) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ roots ν
    let Q := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ roots η
    ∃ T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val (u : G) =
        (centeredSineKernelMoment s κ)⁻¹ • μ₀ (r (-(Real.pi / 2)))
          (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
            f.val.val ((r t * u : K) : G))) ∧
      ∀ (f : P.toSubmodule) (g : Q.toSubmodule) (v : W),
        (∀ u : K, f.val.val (u : G) = μ₀ u v) →
        (∀ u : K, g.val.val (u : G) = μ₀ u v) → T f = g := by
  intro P Q
  classical
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let C := B.comap K.subtype
  let U := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, EK) (MonoidHom.id K)
    C.subtype (μ₀.comp C.subtype)
  have he (ξ : A →ₗ[ℝ] ℂ) :
      let R := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ roots ξ
      ∃ e : Representation.Equiv R.toRepresentation U.toRepresentation,
        ∀ (f : R.toSubmodule) (u : K), (e f).val.val u = f.val.val (u : G) := by
    intro R
    let j := K.subtype.subgroupComap B
    let σ := normalizedInducingRepresentation m logA δ roots ξ
    have hσres : σ.comp j = μ₀.comp C.subtype :=
      (normalizedInducingRepresentation_comp m logA δ roots ξ j hlogM).trans hres
    have hi : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (K.subtype : K → G) :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom K.subtype continuous_subtype_val
    have hσ (v : W) : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, W) ∞ (fun y : B ↦ σ y v) :=
      contMDiff_normalizedInducingRepresentation 𝓘(ℝ, EB) m logA δ roots ξ hm hlog v
    obtain ⟨eK, heK⟩ := exists_equiv_smoothFiniteCoinduced_restriction
      𝓘(ℝ, EG) B K 𝓘(ℝ, EB) 𝓘(ℝ, EK) σ hi b k hBK hb hk
        (contMDiff_finiteRepresentation_action σ hσ)
    obtain ⟨eC, heC, _⟩ := exists_equiv_differentiatedInduction_of_equal_inducing
      𝓘(ℝ, EK) (MonoidHom.id K) C.subtype (σ.comp j) (μ₀.comp C.subtype) hσres
    refine ⟨eK.trans eC, ?_⟩
    intro f u
    change (eC (eK f)).val.val u = f.val.val (u : G)
    rw [heC, heK]
  obtain ⟨eν, heν⟩ := he ν
  obtain ⟨eη, heη⟩ := he η
  obtain ⟨T₀, hT₀, hTμ⟩ := exists_normalized_real_pseudospherical_rankOne_integral
    𝓘(ℝ, EK) C r hr h0 hadd hπ hconj μ₀ hs hκ hweights
  let T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation :=
    (eη.symm.toIntertwiningMap.comp T₀).comp eν.toIntertwiningMap
  have hinv (f : U.toSubmodule) (u : K) :
      (eη.symm f).val.val (u : G) = f.val.val u := by
    have h := heη (eη.symm f) u
    rw [eη.apply_symm_apply] at h
    exact h.symm
  refine ⟨T, ?_, ?_⟩
  · intro f u
    change (eη.symm (T₀ (eν f))).val.val (u : G) = _
    rw [hinv, hT₀]
    simp only [heν]
  · intro f g v hf hg
    have hν (u : K) : (eν f).val.val u = μ₀ u v := (heν f u).trans (hf u)
    have hg' : eν f = eη g := by
      apply Subtype.ext
      apply Subtype.ext
      funext u
      exact (hν u).trans (((heη g u).trans (hg u)).symm)
    change eη.symm (T₀ (eν f)) = g
    rw [hTμ (eν f) v hν, hg', eη.symm_apply_apply]

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionNonzero
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactFiniteInvariantInnerProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactHermitianSignSubspaces
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactInductionHaarHermitianForm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteSubrepresentations

/-! # Detection of a negative Hermitian diagonal by compact induction -/

noncomputable section

open Representation MeasureTheory
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance (priority := 25) compactHaarSignModuleReal
    (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance (priority := 25) compactHaarSignScalarTower
    (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The Haar integral on compact induction detects every negative
diagonal value of the inducing Hermitian form, provided the right
translation representation has a smooth locally finite scalar function
with strict maximum at the identity on the inducing compact group.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_negative_compactInductionHaar_diagonal_of_negative
    {C EC HC K EK HK V : Type*}
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
    [MeasurableSpace C] [BorelSpace C] [MeasurableMul C]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
    {IC : ModelWithCorners ℝ EC HC} [ChartedSpace HC C]
    [Group K] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK K] [LieGroup IK ∞ K]
    [BoundarylessManifold IK K] [T2Space K]
    [AddCommGroup V] [Module ℂ V]
    (μ : Measure C) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (ν : Measure K) [IsFiniteMeasure ν] [Measure.IsOpenPosMeasure ν]
    (i : C →* K) (hi : Continuous i) (q : K → ℝ) (hq : Continuous q)
    (hq₀ : ∀ k, 0 ≤ q k) (hq₁ : q 1 = 1) (hpeak : ∀ c ≠ 1, q (i c) < 1)
    (hqsm : trivialCoinducedScalar (fun k ↦ (q k : ℂ)) ∈
      smoothLocallyFinitePart IK (coind (1 : PUnit.{1} →* K) (Representation.trivial ℂ PUnit.{1} ℂ)))
    (ρ : Representation ℂ C V) (hρ : IsSmoothLocallyFinite (I := IC) ρ)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (hC : ∀ c v w, b (ρ c v) (ρ c w) = b v w)
    (v : V) (hv : (b v v).re < 0) :
    ∃ f : (smoothLocallyFinitePart IK (coind i ρ)).toSubmodule,
      (∫ k, b (f.val.val k) (f.val.val k) ∂ν).re < 0 := by
  obtain ⟨S, hvS, hS, hs⟩ := hρ v
  have hs : IsSmoothFiniteRepresentation (I := IC) hS S.toRepresentation :=
    smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hs
  let : Module.Finite ℂ S.toSubmodule := hS
  let j : S.toRepresentation.IntertwiningMap ρ :=
    ⟨S.toSubmodule.subtype, by intro c; ext; rfl⟩
  let bS : S.toSubmodule →ₗ⋆[ℂ] S.toSubmodule →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y ↦ b (j x) (j y))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp)
  have hbS : bS.IsSymm := ⟨fun x y ↦ hb.eq (j x) (j y)⟩
  have hCS (c : C) (x y : S.toSubmodule) : bS (S.toRepresentation c x)
      (S.toRepresentation c y) = bS x y := hC c (j x) (j y)
  obtain ⟨p, hp⟩ := exists_invariantInnerProduct_of_smoothFinite_compact μ
    S.toRepresentation hS hs
  let : InnerProductSpace.Core ℂ S.toSubmodule := p
  let : NormedAddCommGroup S.toSubmodule :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ S.toSubmodule := InnerProductSpace.ofCore inferInstance
  let w : S.toSubmodule := ⟨v, hvS⟩
  obtain ⟨U, ⟨u, hu⟩, hneg⟩ := exists_negativeDefinite_subrepresentation_of_inner_invariant
    S.toRepresentation hp bS hbS hCS w hv
  let l : U.toRepresentation.IntertwiningMap S.toRepresentation :=
    ⟨U.toSubmodule.subtype, by intro c; ext; rfl⟩
  let : Module.Finite ℂ U.toSubmodule := Module.Finite.of_injective
    l.toLinearMap Subtype.val_injective
  let : NormedSpace ℝ U.toSubmodule := NormedSpace.restrictScalars ℝ ℂ U.toSubmodule
  have hU : IsSmoothFiniteRepresentation (I := IC)
      (inferInstance : Module.Finite ℂ U.toSubmodule) U.toRepresentation :=
    isSmoothFiniteRepresentation_of_injective_intertwiner l Subtype.val_injective
      inferInstance hS hs
  have hUc (x : U.toSubmodule) : Continuous (fun c ↦ U.toRepresentation c x) :=
    (contMDiff_linearMap_finite_orbit inferInstance U.toRepresentation hU LinearMap.id x).continuous
  obtain ⟨f, hf⟩ := exists_smoothCompactCoinduced_eval_ne_zero_of_peak μ i hi q hq
    hq₀ hq₁ hpeak hqsm U.toRepresentation hUc u hu
  let F := smoothLocallyFinitePartMap IK (coindMap i (j.comp l)) f
  have hF (k : K) : F.val.val k = j (l (f.val.val k)) := rfl
  let a (k : K) := (b (F.val.val k) (F.val.val k)).re
  have hval (k : K) (hk : f.val.val k ≠ 0) : a k < 0 := by
    have hx : l (f.val.val k) ≠ 0 := fun hz ↦ hk (Subtype.ext hz)
    have hn := hneg (l (f.val.val k)) (f.val.val k).property hx
    rw [show a k = (bS (l (f.val.val k)) (l (f.val.val k))).re by simp only [a, hF, bS]; rfl]
    exact hn
  have ha (k : K) : a k ≤ 0 := by
    by_cases hk : f.val.val k = 0
    · simp [a, hF, hk]
    · exact (hval k hk).le
  have hc : Continuous (fun k ↦ b (F.val.val k) (F.val.val k)) :=
    (compactInducedValue_sesquilinear_exp_derivative (IK := IK) i ρ b 0 F F).1
  have hac : Continuous a := Complex.continuous_re.comp hc
  have hi₀ : Integrable (fun k ↦ b (F.val.val k) (F.val.val k)) ν :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hai : Integrable a ν :=
    hac.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn := integral_pos_of_integrable_nonneg_nonzero hac.neg hai.neg
    (fun k ↦ neg_nonneg.mpr (ha k)) (ne_of_gt (neg_pos.mpr (hval 1 hf)))
  refine ⟨F, ?_⟩
  change RCLike.re (∫ k, b (F.val.val k) (F.val.val k) ∂ν) < 0
  rw [← integral_re hi₀]
  change (∫ k, a k ∂ν) < 0
  change 0 < ∫ k, -a k ∂ν at hn
  rwa [integral_neg, neg_pos] at hn

set_option backward.isDefEq.respectTransparency false in
/-- The Haar diagonal detects both signs of the inducing form under
the scalar peak hypothesis.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem compactInductionHaar_diagonal_detects_signs
    {C EC HC K EK HK V : Type*}
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
    [MeasurableSpace C] [BorelSpace C] [MeasurableMul C]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
    {IC : ModelWithCorners ℝ EC HC} [ChartedSpace HC C]
    [Group K] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK K] [LieGroup IK ∞ K]
    [BoundarylessManifold IK K] [T2Space K]
    [AddCommGroup V] [Module ℂ V]
    (μ : Measure C) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (ν : Measure K) [IsFiniteMeasure ν] [Measure.IsOpenPosMeasure ν]
    (i : C →* K) (hi : Continuous i) (q : K → ℝ) (hq : Continuous q)
    (hq₀ : ∀ k, 0 ≤ q k) (hq₁ : q 1 = 1) (hpeak : ∀ c ≠ 1, q (i c) < 1)
    (hqsm : trivialCoinducedScalar (fun k ↦ (q k : ℂ)) ∈
      smoothLocallyFinitePart IK (coind (1 : PUnit.{1} →* K) (Representation.trivial ℂ PUnit.{1} ℂ)))
    (ρ : Representation ℂ C V) (hρ : IsSmoothLocallyFinite (I := IC) ρ)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (hC : ∀ c v w, b (ρ c v) (ρ c w) = b v w) :
    (∀ v, (b v v).re < 0 →
      ∃ f : (smoothLocallyFinitePart IK (coind i ρ)).toSubmodule,
        (∫ k, b (f.val.val k) (f.val.val k) ∂ν).re < 0) ∧
    (∀ v, 0 < (b v v).re →
      ∃ f : (smoothLocallyFinitePart IK (coind i ρ)).toSubmodule,
        0 < (∫ k, b (f.val.val k) (f.val.val k) ∂ν).re) := by
  refine ⟨exists_negative_compactInductionHaar_diagonal_of_negative μ ν i hi q hq
    hq₀ hq₁ hpeak hqsm ρ hρ b hb hC, ?_⟩
  intro v hv
  have hb' : (-b).IsSymm := ⟨fun x y ↦ by simp only [LinearMap.neg_apply, map_neg, hb.eq]⟩
  have hC' (c : C) (x y : V) : (-b) (ρ c x) (ρ c y) = (-b) x y := by
    simp only [LinearMap.neg_apply, hC]
  have hv' : ((-b) v v).re < 0 := by
    simpa only [LinearMap.neg_apply, Complex.neg_re, neg_lt_zero] using hv
  obtain ⟨f, hf⟩ := exists_negative_compactInductionHaar_diagonal_of_negative μ ν i hi q hq
    hq₀ hq₁ hpeak hqsm ρ hρ (-b) hb' hC' v hv'
  exact ⟨f, by simpa only [LinearMap.neg_apply, integral_neg, Complex.neg_re, neg_lt_zero] using hf⟩

end Langlands.RealCoveringGroups

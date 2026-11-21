import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteOrbitSesquilinear
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactInductionHaarPairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianForms

/-! # The Haar integral of a sesquilinear form in compact induction -/

noncomputable section

open Representation MeasureTheory
open scoped ContDiff Manifold ComplexConjugate

namespace Langlands.RealCoveringGroups

local instance (priority := 25) compactInductionHaarHermitianModuleReal
    (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance (priority := 25) compactInductionHaarHermitianScalarTower
    (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

variable {C K EK HK V : Type*} [Group C] [Group K] [TopologicalSpace K]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK K] [LieGroup IK ∞ K]
  [BoundarylessManifold IK K] [T2Space K] [AddCommGroup V] [Module ℂ V]
  (i : C →* K) (ρ : Representation ℂ C V)

local notation "T" => smoothLocallyFinitePart IK (coind i ρ)
local notation "π" => Subrepresentation.toRepresentation (smoothLocallyFinitePart IK (coind i ρ))
local notation "dK" => smoothLocallyFiniteDifferential
  (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind i ρ))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Pointwise sesquilinear pairing on compactly induced functions has
the product rule along the compact exponential lines, using evaluation
at the identity on the differentiated right translates.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem compactInducedValue_sesquilinear_exp_derivative
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (Z : GroupLieAlgebra IK K) (v w : (T).toSubmodule) :
    let γ (t : ℝ) := lieGroupExp (I := IK) (t • Z)
    let f (k : K) := b (v.val.val k) (w.val.val k)
    let df (k : K) := b ((dK Z (π k v)).val.val 1) (w.val.val k) +
      b (v.val.val k) ((dK Z (π k w)).val.val 1)
    Continuous f ∧ Continuous df ∧
      ∀ t k, HasDerivAt (fun s ↦ f (γ s * k)) (df (γ t * k)) t := by
  let ev : (T).toSubmodule →ₗ[ℂ] V :=
    (LinearMap.proj (1 : K)).comp ((coindV i ρ).subtype.comp (T).toSubmodule.subtype)
  let B : (T).toSubmodule →ₗ⋆[ℂ] (T).toSubmodule →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun v w ↦ b (ev v) (ev w))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp)
  have hev (k : K) (u : (T).toSubmodule) : ev (π k u) = u.val.val k := by
    change u.val.val (1 * k) = u.val.val k
    rw [one_mul]
  have hB (u z : (T).toSubmodule) : B u z = b (ev u) (ev z) := rfl
  have hd (k : K) (u : (T).toSubmodule) : ev (dK Z (π k u)) =
      (dK Z (π k u)).val.val 1 := rfl
  have h := smoothLocallyFiniteOrbit_sesquilinear_exp_derivative π
    (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind i ρ)) B Z v w
  simpa only [hB, hev, hd] using h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1250000 in
/-- The Haar integral of the pointwise Hermitian pairing is a
compact-invariant Hermitian form on the compactly induced space.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_compactInductionHaarHermitianForm
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
    (μ : Measure K) [IsFiniteMeasure μ] [Measure.IsMulRightInvariant μ]
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.IsSymm) :
    ∃ B : (T).toSubmodule →ₗ⋆[ℂ] (T).toSubmodule →ₗ[ℂ] ℂ,
      (∀ v w, B v w = ∫ k, b (v.val.val k) (w.val.val k) ∂μ) ∧
      B.IsSymm ∧ (∀ k v w, B (π k v) (π k w) = B v w) := by
  let f (v w : (T).toSubmodule) (k : K) := b (v.val.val k) (w.val.val k)
  have hc (v w : (T).toSubmodule) : Continuous (f v w) :=
    (compactInducedValue_sesquilinear_exp_derivative (IK := IK) i ρ b 0 v w).1
  have hi (v w : (T).toSubmodule) : Integrable (f v w) μ :=
    (hc v w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let B₀ (v w : (T).toSubmodule) : ℂ := ∫ k, f v w k ∂μ
  let B : (T).toSubmodule →ₗ⋆[ℂ] (T).toSubmodule →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) B₀
      (fun v w u ↦ by
        change B₀ (v + w) u = B₀ v u + B₀ w u
        simp only [B₀, ← integral_add (hi v u) (hi w u)]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun k ↦ by
          change b (v.val.val k + w.val.val k) (u.val.val k) = _
          simp [f])
      (fun z v w ↦ by
        change B₀ (z • v) w = conj z * B₀ v w
        simp only [B₀, ← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun k ↦ by
          change b (z • v.val.val k) (w.val.val k) = _
          simp [f])
      (fun v w u ↦ by
        change B₀ v (w + u) = B₀ v w + B₀ v u
        simp only [B₀, ← integral_add (hi v w) (hi v u)]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun k ↦ by
          change b (v.val.val k) (w.val.val k + u.val.val k) = _
          simp [f])
      (fun z v w ↦ by
        change B₀ v (z • w) = z * B₀ v w
        simp only [B₀, ← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun k ↦ by
          change b (v.val.val k) (z • w.val.val k) = _
          simp [f])
  refine ⟨B, fun _ _ ↦ rfl, ⟨?_⟩, ?_⟩
  · intro v w
    change conj (∫ k, f v w k ∂μ) = ∫ k, f w v k ∂μ
    rw [← integral_conj]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun k ↦ hb.eq (v.val.val k) (w.val.val k)
  · intro k v w
    change (∫ x, f v w (x * k) ∂μ) = ∫ x, f v w x ∂μ
    exact integral_mul_right_eq_self (f v w) k

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- The Haar integral pairs two actions with the same compact differential
term when the two inducing differentials together give the divergence.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_invariant_compactInductionHaarHermitianForm_of_mixed_divergence
    {g J : Type*} [Fintype J]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
    (μ : Measure K) [IsFiniteMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (Z : J → GroupLieAlgebra IK K)
    (a : g → J → K → ℝ) (Da : g → J → ℝ → K → ℝ)
    (ha : ∀ X j, Continuous (a X j))
    (hDa : ∀ X j, Continuous fun p : ℝ × K ↦ Da X j p.1 p.2)
    (hda : ∀ X j t k, HasDerivAt
      (fun s ↦ a X j (lieGroupExp (I := IK) (s • Z j) * k)) (Da X j t k) t)
    (D₁ D₂ : g → K → Module.End ℂ V) (m : g → K → ℝ)
    (hdiv : ∀ X k, (∑ j, Da X j 0 k) = m X k)
    (hD : ∀ X k v w, b (D₁ X k v) w + b v (D₂ X k w) = (m X k : ℂ) * b v w)
    (A₁ A₂ : g → (T).toSubmodule → (T).toSubmodule)
    (hEval₁ : ∀ X v k, (A₁ X v).val.val k = D₁ X k (v.val.val k) +
      ∑ j, a X j k • (dK (Z j) (π k v)).val.val 1)
    (hEval₂ : ∀ X v k, (A₂ X v).val.val k = D₂ X k (v.val.val k) +
      ∑ j, a X j k • (dK (Z j) (π k v)).val.val 1) :
    ∃ B : (T).toSubmodule →ₗ⋆[ℂ] (T).toSubmodule →ₗ[ℂ] ℂ,
      (∀ v w, B v w = ∫ k, b (v.val.val k) (w.val.val k) ∂μ) ∧
      B.IsSymm ∧ (∀ k v w, B (π k v) (π k w) = B v w) ∧
      ∀ X v w, B (A₁ X v) w + B v (A₂ X w) = 0 := by
  obtain ⟨B, hB, hsym, hK⟩ := exists_compactInductionHaarHermitianForm (IK := IK) i ρ μ b hb
  refine ⟨B, hB, hsym, hK, ?_⟩
  intro X v w
  let : ContinuousMul K := ⟨(contMDiff_mul (I := IK) (n := ∞)).continuous⟩
  let γ (j : J) (t : ℝ) := lieGroupExp (I := IK) (t • Z j)
  have hγ (j : J) : Continuous (γ j) := (contMDiff_lieGroupExp_smul (Z j)).continuous
  have hγ₀ (j : J) : γ j 0 = 1 := by simp [γ, lieGroupExp_zero]
  let f (k : K) := b (v.val.val k) (w.val.val k)
  let df (j : J) (k : K) :=
    b ((dK (Z j) (π k v)).val.val 1) (w.val.val k) +
      b (v.val.val k) ((dK (Z j) (π k w)).val.val 1)
  have hf : Continuous f :=
    (compactInducedValue_sesquilinear_exp_derivative (IK := IK) i ρ b 0 v w).1
  have hdf (j : J) : Continuous (df j) ∧
      ∀ t k, HasDerivAt (fun s ↦ f (γ j s * k)) (df j (γ j t * k)) t :=
    (compactInducedValue_sesquilinear_exp_derivative (IK := IK) i ρ b (Z j) v w).2
  let s (j : J) (k : K) : ℂ := (Da X j 0 k : ℂ) * f k + (a X j k : ℂ) * df j k
  have hs (j : J) : (∫ k, s j k ∂μ) = 0 := by
    have htr : Continuous (fun p : ℝ × K ↦ γ j p.1 * p.2) :=
      ((hγ j).comp continuous_fst).mul continuous_snd
    have h := integral_leftTranslation_product_derivative_eq_zero μ (γ j) (hγ j) (hγ₀ j)
      (fun k ↦ (a X j k : ℂ)) f (fun t k ↦ (Da X j t k : ℂ))
      (fun t k ↦ df j (γ j t * k))
      (Complex.continuous_ofReal.comp (ha X j)) hf
      (Complex.continuous_ofReal.comp (hDa X j)) ((hdf j).1.comp htr)
      (fun t k ↦ (hda X j t k).ofReal_comp) (hdf j).2
    simpa only [s, hγ₀, one_mul] using h
  have hsi (j : J) : Integrable (s j) μ := by
    have h0 : Continuous (fun k : K ↦ ((0 : ℝ), k)) := continuous_const.prodMk continuous_id
    have h : Continuous (s j) :=
      ((Complex.continuous_ofReal.comp ((hDa X j).comp h0)).mul hf).add
        ((Complex.continuous_ofReal.comp (ha X j)).mul (hdf j).1)
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp (k : K) :
      b ((A₁ X v).val.val k) (w.val.val k) + b (v.val.val k) ((A₂ X w).val.val k) =
        ∑ j, s j k := by
    rw [hEval₁ X v k, hEval₂ X w k, map_add, LinearMap.add_apply, map_add,
      map_sum, LinearMap.sum_apply, map_sum, add_add_add_comm, hD, ← Finset.sum_add_distrib]
    have hscalar (j : J) :
        b (a X j k • (dK (Z j) (π k v)).val.val 1) (w.val.val k) +
          b (v.val.val k) (a X j k • (dK (Z j) (π k w)).val.val 1) =
          (a X j k : ℂ) * df j k := by
      rw [← algebraMap_smul ℂ (a X j k) ((dK (Z j) (π k v)).val.val 1),
        ← algebraMap_smul ℂ (a X j k) ((dK (Z j) (π k w)).val.val 1),
        map_smulₛₗ, LinearMap.smul_apply, map_smul]
      simp only [RCLike.algebraMap_eq_ofReal, smul_eq_mul, df, mul_add]
      congr 2
      exact Complex.conj_ofReal (a X j k)
    simp only [hscalar, s, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, hdiv, f]
  have hi (u z : (T).toSubmodule) : Integrable (fun k ↦ b (u.val.val k) (z.val.val k)) μ :=
    (compactInducedValue_sesquilinear_exp_derivative (IK := IK) i ρ b 0 u z).1
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hB, hB, ← integral_add (hi (A₁ X v) w) (hi v (A₂ X w))]
  calc
    _ = ∫ k, ∑ j, s j k ∂μ := integral_congr_ae (Filter.Eventually.of_forall hp)
    _ = ∑ j, ∫ k, s j k ∂μ := integral_finsetSum _ (fun j _ ↦ hsi j)
    _ = 0 := Finset.sum_eq_zero (fun j _ ↦ hs j)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- The Haar integral of an arbitrary Hermitian form is infinitesimally
invariant when the normalized inducing contribution is the divergence
of the compact translation term.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_invariant_compactInductionHaarHermitianForm_of_divergence
    {g J : Type*} [Fintype J]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
    (μ : Measure K) [IsFiniteMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (Z : J → GroupLieAlgebra IK K)
    (a : g → J → K → ℝ) (Da : g → J → ℝ → K → ℝ)
    (ha : ∀ X j, Continuous (a X j))
    (hDa : ∀ X j, Continuous fun p : ℝ × K ↦ Da X j p.1 p.2)
    (hda : ∀ X j t k, HasDerivAt
      (fun s ↦ a X j (lieGroupExp (I := IK) (s • Z j) * k)) (Da X j t k) t)
    (D : g → K → Module.End ℂ V) (m : g → K → ℝ)
    (hdiv : ∀ X k, (∑ j, Da X j 0 k) = m X k)
    (hD : ∀ X k v w, b (D X k v) w + b v (D X k w) = (m X k : ℂ) * b v w)
    (A : g → (T).toSubmodule → (T).toSubmodule)
    (hEval : ∀ X v k, (A X v).val.val k = D X k (v.val.val k) +
      ∑ j, a X j k • (dK (Z j) (π k v)).val.val 1) :
    ∃ B : (T).toSubmodule →ₗ⋆[ℂ] (T).toSubmodule →ₗ[ℂ] ℂ,
      (∀ v w, B v w = ∫ k, b (v.val.val k) (w.val.val k) ∂μ) ∧
      B.IsSymm ∧ (∀ k v w, B (π k v) (π k w) = B v w) ∧
      ∀ X v w, B (A X v) w + B v (A X w) = 0 :=
  exists_invariant_compactInductionHaarHermitianForm_of_mixed_divergence
    i ρ μ b hb Z a Da ha hDa hda D D m hdiv hD A A hEval hEval

end Langlands.RealCoveringGroups

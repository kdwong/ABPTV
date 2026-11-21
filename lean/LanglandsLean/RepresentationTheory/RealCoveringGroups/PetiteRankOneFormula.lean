import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteRankOneWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.StandardRankOneAbsoluteScalars
import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylOperators

/-!
# The normalized simple intertwiner on a petite multiplicity space

The home entry is `unitary_shimura.petite_simple_intertwiner`.
The standard family retains its analytic definition from Lemma 13.13.
Its equality with the rational Weyl factor is proved after evaluation.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [CompleteSpace W]

omit [IsScalarTower ℝ ℂ W] [CompleteSpace W] in
/-- The centered normalizer is unchanged by reversal of the minimal weight. -/
theorem IsNormalizedRankOneMultiplicityFamily.neg
    {C : Subgroup K} {r : ℝ → K} {μ : Representation ℂ K V}
    {μ₀ : Representation ℂ K W} {κ : ℝ}
    {S : ℂ → Module.End ℂ
      (Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype))}
    (hS : IsNormalizedRankOneMultiplicityFamily C r μ μ₀ κ S) :
    IsNormalizedRankOneMultiplicityFamily C r μ μ₀ (-κ) S := by
  refine ⟨hS.1, ?_⟩
  intro s hs φ v
  rw [hS.2 s hs φ v]
  simp only [rankOneMultiplicityIntegral, centeredSineKernelMoment_neg]

variable (C : Subgroup K) (r : ℝ → K) (hπ : r Real.pi ∈ C)
  (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W)
  (Q : Module.End ℂ
    (Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype)))
  (hQ : ∀ φ v, (Q φ) v = μ₀ (r (Real.pi / 2))
    (φ (μ (r (-(Real.pi / 2))) v)))

include hπ hQ

set_option backward.isDefEq.respectTransparency false in
/-- Equation (13.17) on the actual absolute-weight subspace, with arbitrary multiplicity.

Blueprint: unitary_shimura.petite_simple_intertwiner
-/
theorem quarter_conjugation_absolute_weight {κ : ℝ}
    (hκ : κ = 0 ∨ κ = 1 / 2 ∨ κ = -(1 / 2))
    (hweights : ∀ w : W, ∃ w₁ w₂ : W, w = w₁ + w₂ ∧
      (∀ t : ℝ, μ₀ (r t) w₁ =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
      ∀ t : ℝ, μ₀ (r t) w₂ =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • w₂)
    (n : ℕ)
    (φ : Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype))
    (v : V) (hv : v ∈ absoluteRotationWeightSpace μ r (κ + 2 * (n : ℝ))) :
    (Q φ) v = (-1 : ℂ) ^ n • φ v := by
  obtain ⟨v₁, h₁, v₂, h₂, he⟩ := Submodule.mem_sup.mp hv
  have hp := quarter_conjugation_rotation_weight C r hπ μ μ₀ hκ hweights (n : ℤ) φ v₁
    (by simpa only [Int.cast_natCast] using h₁)
  have hnegκ : -κ = 0 ∨ -κ = 1 / 2 ∨ -κ = -(1 / 2) := by
    rcases hκ with rfl | rfl | rfl <;> norm_num
  have hm := quarter_conjugation_rotation_weight C r hπ μ μ₀ hnegκ
    (rotation_weight_decomposition_neg r μ₀ κ hweights) (-(n : ℤ)) φ v₂
    (by
      have heq : -κ + 2 * ((-(n : ℤ) : ℤ) : ℝ) = -(κ + 2 * (n : ℝ)) := by
        push_cast
        ring
      simpa only [heq] using h₂)
  rw [← he, map_add, map_add, smul_add, hQ φ v₁, hQ φ v₂, hp, hm]
  have hsign : (-1 : ℂ) ^ (-(n : ℤ)) = (-1 : ℂ) ^ n := by
    rw [zpow_neg, ← inv_zpow, inv_neg_one, zpow_natCast]
  rw [hsign, zpow_natCast]

section Petite

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace K] [ChartedSpace H K]
  [Module ℝ V] [IsScalarTower ℝ ℂ V]
  (hV : Module.Finite ℂ V) (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
  (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
  (hadd : ∀ s t, r (s + t) = r s * r t) (h4 : r (4 * Real.pi) = 1)
  (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
    (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
  {κ : ℝ} (hκ : κ = 0 ∨ κ = 1 / 2)
  (hweights : ∀ w : W, ∃ w₁ w₂ : W, w = w₁ + w₂ ∧
    (∀ t : ℝ, μ₀ (r t) w₁ =
      Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
    ∀ t : ℝ, μ₀ (r t) w₂ =
      Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • w₂)
  (S : ℂ → Module.End ℂ
    (Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype)))
  (hS : IsNormalizedRankOneMultiplicityFamily C r μ μ₀ κ S)

include hV hμ hr h0 hadd h4 hlevel hκ hweights hS

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- On petite multiplicities the positive-real standard integral is the normalized
Weyl factor. All contributing and forbidden source weights are accounted for.

Blueprint: unitary_shimura.petite_simple_intertwiner
-/
theorem petite_rankOne_positive_formula (s : ℝ) (hs : 0 < s) :
    S (s : ℂ) = normalizedWeylFactor Q ((s : ℂ) / ((1 - κ : ℝ) : ℂ)) := by
  let a : ℝ := 1 - κ
  have ha : 0 < a := by rcases hκ with rfl | rfl <;> norm_num [a]
  have hden : 1 + (s : ℂ) / (a : ℂ) ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    have hreal : 1 + s / a > 0 := by positivity
    norm_cast at hre
    linarith
  have hκ' : κ = 0 ∨ κ = 1 / 2 ∨ κ = -(1 / 2) := hκ.imp_right Or.inl
  have hκneg : -κ = 0 ∨ -κ = 1 / 2 ∨ -κ = -(1 / 2) := by
    rcases hκ with rfl | rfl <;> norm_num
  have hnegative := rotation_weight_decomposition_neg r μ₀ κ hweights
  have hon (η : ℝ) (hη : η = 0 ∨ η = 1 / 2 ∨ η = -(1 / 2))
      (hwη : ∀ w : W, ∃ w₁ w₂ : W, w = w₁ + w₂ ∧
        (∀ t : ℝ, μ₀ (r t) w₁ =
          Complex.exp (((η * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
        ∀ t : ℝ, μ₀ (r t) w₂ =
          Complex.exp (((-η * t : ℝ) : ℂ) * Complex.I) • w₂)
      (hSη : IsNormalizedRankOneMultiplicityFamily C r μ μ₀ η S)
      (n : ℕ) (hn : n = 0 ∨ (n = 1 ∧ 1 + η = a))
      (φ : Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype))
      (v : V) (hv : v ∈ absoluteRotationWeightSpace μ r (η + 2 * (n : ℝ))) :
      (S (s : ℂ) φ) v =
        (normalizedWeylFactor Q ((s : ℂ) / (a : ℂ)) φ) v := by
    have hscalar := hSη.2 s hs φ v
    obtain ⟨v₁, h₁, v₂, h₂, he⟩ := Submodule.mem_sup.mp hv
    have hi := rankOneMultiplicityIntegral_equivariant_weight_pair C r hπ μ μ₀ hs
      hη hwη n φ v₁ v₂ ((mem_rotationWeightSpace μ r _ v₁).mp h₁)
        ((mem_rotationWeightSpace μ r _ v₂).mp h₂)
    rw [he] at hi
    rw [hscalar, hi]
    have hquarter := quarter_conjugation_absolute_weight C r hπ μ μ₀ Q hQ hη hwη n φ v hv
    change _ = (1 + (s : ℂ) / (a : ℂ))⁻¹ •
      (φ v + ((s : ℂ) / (a : ℂ)) • (Q φ) v)
    rw [hquarter]
    rcases hn with rfl | ⟨rfl, hηa⟩
    · simp only [rankOneScalarProduct_zero, pow_zero, one_smul]
      calc
        φ v = (1 + (s : ℂ) / (a : ℂ))⁻¹ •
            ((1 + (s : ℂ) / (a : ℂ)) • φ v) := by
              rw [smul_smul, inv_mul_cancel₀ hden, one_smul]
        _ = _ := by rw [add_smul, one_smul]
    · have heq : ((1 + η : ℝ) : ℂ) = (a : ℂ) := by exact_mod_cast hηa
      simp only [rankOneScalarProduct, Finset.prod_range_one, Nat.cast_zero, mul_zero,
        add_zero, heq, pow_one, smul_smul]
      have hc : ((a : ℂ) - s) / ((a : ℂ) + s) =
          (1 + (s : ℂ) / (a : ℂ))⁻¹ * (1 - (s : ℂ) / (a : ℂ)) := by
        have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
        have has : (a : ℂ) + s ≠ 0 := by
          simpa only [Complex.ofReal_add] using
            Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos ha hs))
        field_simp
        <;> ring
      rw [hc, mul_smul, sub_smul, one_smul]
      congr 1
      module
  ext φ v
  let L : V →ₗ[ℂ] W := (S (s : ℂ) φ).toLinearMap -
    (normalizedWeylFactor Q ((s : ℂ) / (a : ℂ)) φ).toLinearMap
  have hker : (⨆ k : ℝ, rotationWeightSpace μ r k) ≤ LinearMap.ker L := by
    refine iSup_le fun k v hv ↦ ?_
    change (S (s : ℂ) φ) v -
      (normalizedWeylFactor Q ((s : ℂ) / (a : ℂ)) φ) v = 0
    rw [sub_eq_zero]
    by_cases hv0 : v = 0
    · simp [hv0]
    have hk := abs_rotation_weight_le_of_level hV μ hμ r hr h0 hadd hlevel k v hv hv0
    by_cases hc : (∃ n : ℤ, k = κ + 2 * (n : ℝ)) ∨
        (∃ n : ℤ, k = -κ + 2 * (n : ℝ))
    · rcases petite_compatible_rotation_weights hκ hk hc with
        ⟨hzero, hk⟩ | ⟨hhalf, hk⟩
      · subst κ
        rcases hk with rfl | rfl | rfl
        · exact hon 0 (Or.inl rfl) hweights hS 0 (Or.inl rfl) φ v
            (by simpa [absoluteRotationWeightSpace] using (Submodule.mem_sup_left hv :
              v ∈ absoluteRotationWeightSpace μ r 0))
        · exact hon 0 (Or.inl rfl) hweights hS 1 (Or.inr ⟨rfl, by simp [a]⟩) φ v
            (by simpa [absoluteRotationWeightSpace] using (Submodule.mem_sup_left hv :
              v ∈ absoluteRotationWeightSpace μ r 2))
        · exact hon 0 (Or.inl rfl) hweights hS 1 (Or.inr ⟨rfl, by simp [a]⟩) φ v
            (by simpa [absoluteRotationWeightSpace] using (Submodule.mem_sup_right hv :
              v ∈ absoluteRotationWeightSpace μ r 2))
      · subst κ
        rcases hk with rfl | rfl | rfl | rfl
        · apply hon (1 / 2) (Or.inr (Or.inl rfl)) hweights hS 0 (Or.inl rfl) φ v
          convert (Submodule.mem_sup_left hv :
            v ∈ absoluteRotationWeightSpace μ r (1 / 2)) using 1 <;>
              norm_num [absoluteRotationWeightSpace]
        · apply hon (1 / 2) (Or.inr (Or.inl rfl)) hweights hS 0 (Or.inl rfl) φ v
          convert (Submodule.mem_sup_right hv :
            v ∈ absoluteRotationWeightSpace μ r (1 / 2)) using 1 <;>
              norm_num [absoluteRotationWeightSpace]
        · apply hon (-(1 / 2)) (Or.inr (Or.inr rfl)) hnegative hS.neg 1
            (Or.inr ⟨rfl, by norm_num [a]⟩) φ v
          convert (Submodule.mem_sup_left hv :
            v ∈ absoluteRotationWeightSpace μ r (3 / 2)) using 1 <;>
              norm_num [absoluteRotationWeightSpace]
        · apply hon (-(1 / 2)) (Or.inr (Or.inr rfl)) hnegative hS.neg 1
            (Or.inr ⟨rfl, by norm_num [a]⟩) φ v
          convert (Submodule.mem_sup_right hv :
            v ∈ absoluteRotationWeightSpace μ r (3 / 2)) using 1 <;>
              norm_num [absoluteRotationWeightSpace]
    · have hp : ¬ ∃ n : ℤ, k = κ + 2 * (n : ℝ) := fun h ↦ hc (Or.inl h)
      have hm : ¬ ∃ n : ℤ, k = -κ + 2 * (n : ℝ) := fun h ↦ hc (Or.inr h)
      have hzero (ψ : Representation.IntertwiningMap
          (μ.comp C.subtype) (μ₀.comp C.subtype)) : ψ v = 0 :=
        intertwiner_rotationWeight_eq_zero_of_forbidden_weight
          C r hπ μ μ₀ κ k hweights hp hm ψ v hv
      rw [hzero, hzero]
  have hvker := hker (show v ∈ ⨆ k : ℝ, rotationWeightSpace μ r k by
    rw [iSup_rotationWeightSpace_eq_top hV μ hμ r hr h0 hadd h4]
    trivial)
  exact sub_eq_zero.mp hvker

set_option backward.isDefEq.respectTransparency false in
/-- Proposition 13.18 as an equality of meromorphic operator families after every evaluation.

Blueprint: unitary_shimura.petite_simple_intertwiner
-/
theorem petite_rankOne_meromorphic_formula
    (φ : Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype))
    (v : V) (z : ℂ) :
    (fun w ↦ (S w φ) v) =ᶠ[𝓝[≠] z]
      (fun w ↦ (normalizedWeylFactor Q (w / ((1 - κ : ℝ) : ℂ)) φ) v) := by
  let a : ℂ := ((1 - κ : ℝ) : ℂ)
  have hmer : MeromorphicOn
      (fun w : ℂ ↦ (normalizedWeylFactor Q (w / a) φ) v) univ := by
    change MeromorphicOn
      (fun w : ℂ ↦ (1 + w / a)⁻¹ • (φ v + (w / a) • (Q φ) v)) univ
    have hw : MeromorphicOn (fun w : ℂ ↦ w / a) univ :=
      MeromorphicOn.id.div (MeromorphicOn.const a)
    exact ((MeromorphicOn.const 1).add hw).inv.smul
      ((MeromorphicOn.const (φ v)).add (hw.smul (MeromorphicOn.const ((Q φ) v))))
  apply meromorphic_eventuallyEq_of_positive_real (hS.1 φ v) hmer
  intro s hs
  exact congrArg (fun T ↦ (T φ) v)
    (petite_rankOne_positive_formula C r hπ μ μ₀ Q hQ hV hμ hr h0 hadd h4 hlevel
      hκ hweights S hS s hs)

set_option backward.isDefEq.respectTransparency false in
/-- At ordinary parameters, the continuous standard value equals the rational factor.

Blueprint: unitary_shimura.petite_simple_intertwiner
-/
theorem petite_rankOne_ordinary_formula (z : ℂ)
    (hden : 1 + z / ((1 - κ : ℝ) : ℂ) ≠ 0)
    (hcont : ∀ φ v, ContinuousAt (fun w ↦ (S w φ) v) z) :
    S z = normalizedWeylFactor Q (z / ((1 - κ : ℝ) : ℂ)) := by
  ext φ v
  have hfactor : ContinuousAt
      (fun w : ℂ ↦ (normalizedWeylFactor Q (w / ((1 - κ : ℝ) : ℂ)) φ) v) z := by
    change ContinuousAt (fun w : ℂ ↦ (1 + w / ((1 - κ : ℝ) : ℂ))⁻¹ •
      (φ v + (w / ((1 - κ : ℝ) : ℂ)) • (Q φ) v)) z
    exact ((continuousAt_const.add (continuousAt_id.div_const _)).inv₀ hden).smul
      (continuousAt_const.add ((continuousAt_id.div_const _).smul continuousAt_const))
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hcont φ v).tendsto.mono_left nhdsWithin_le_nhds)
    (hfactor.tendsto.mono_left nhdsWithin_le_nhds)
    (petite_rankOne_meromorphic_formula C r hπ μ μ₀ Q hQ hV hμ hr h0 hadd h4 hlevel
      hκ hweights S hS φ v z)

end Petite

end Langlands.RealCoveringGroups

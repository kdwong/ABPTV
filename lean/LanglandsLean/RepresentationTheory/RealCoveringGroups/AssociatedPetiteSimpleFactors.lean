import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactPetiteSimpleIntertwiner
import Mathlib.Analysis.Meromorphic.NormalForm

/-! # The associated-root parameter in the original petite simple factor

Home entry: `unitary_shimura.petite_simple_intertwiner`.
Proposition 13.18 gives the original simple factor with parameter
`z / (1 - κ)`. Substitution of the associated-root parameter proves the
normalized reflection factor, including its ordinary value at zero.
No scalar identity or full-dual comparison is assumed.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {G E H V W : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (A K : Subgroup G) [TopologicalSpace K] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [CompleteSpace W]
  (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W)

local notation "iM" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
local notation "iN" => Subgroup.inclusion (inf_le_left : K ⊓ Subgroup.normalizer A ≤ K)
local notation "M" => CompactMultiplicity A K (μ₀.comp iM) μ

set_option backward.isDefEq.respectTransparency false in
/-- The original simple factor in the associated-root coordinate is the
normalized reflection factor for every nonnegative real parameter. -/
theorem associated_compact_petite_simple_intertwiner
    (hV : Module.Finite ℂ V) (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hW : Module.Finite ℂ W) (hμ₀ : IsSmoothFiniteRepresentation (I := I) hW μ₀)
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t) (h4 : r (4 * Real.pi) = 1)
    (hπ : (r Real.pi : G) ∈ A)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlevel₀ : ∀ z, (imaginaryFiniteRepresentationDifferential hW μ₀ hμ₀
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (κ : ℝ)
    (hTwo : (κ = 0 ∧ r (2 * Real.pi) = 1) ∨
      (κ = 1 / 2 ∧ ∀ w : W, μ₀ (r (2 * Real.pi)) w = -w))
    (n : ↥(K ⊓ Subgroup.normalizer A)) (hn : iN n = r (Real.pi / 2))
    (S : ℂ → Module.End ℂ M)
    (hmer : ∀ φ v, MeromorphicOn (fun z ↦ (S z φ) v) univ)
    (hreal : ∀ (s : ℝ), 0 < s → ∀ φ v, (S (s : ℂ) φ) v =
      rankOneMultiplicityIntegral r μ μ₀ κ s φ.toLinearMap v)
    (hcont : ∀ z : ℂ, 1 + z / ((1 - κ : ℝ) : ℂ) ≠ 0 →
      ∀ φ v, ContinuousAt (fun w ↦ (S w φ) v) z) :
    ∀ s : ℝ, 0 ≤ s →
      S (((1 - κ) * s : ℝ) : ℂ) = normalizedWeylFactor
        (compactMultiplicityRepresentation (μ := μ) (μ₀ := μ₀) rfl
          (QuotientGroup.mk n)) (s : ℂ) := by
  have hκ : κ = 0 ∨ κ = 1 / 2 := hTwo.imp And.left And.left
  have hne : ((1 - κ : ℝ) : ℂ) ≠ 0 := by
    rcases hκ with h | h <;> rw [h] <;> norm_num
  intro s hs
  have hscale : ((((1 - κ) * s : ℝ) : ℂ) / ((1 - κ : ℝ) : ℂ)) = (s : ℂ) := by
    rw [Complex.ofReal_mul]
    exact mul_div_cancel_left₀ _ hne
  have hden : 1 + (s : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + s ≠ 0 by linarith)
  have h := (compact_petite_simple_intertwiner A K μ μ₀ hV hμ hW hμ₀
    r hr h0 hadd h4 hπ hlevel hlevel₀ κ hTwo n hn S hmer hreal).2
      (((1 - κ) * s : ℝ) : ℂ) (by simpa only [hscale] using hden)
      (hcont _ (by simpa only [hscale] using hden))
  simpa only [hscale] using h


set_option backward.isDefEq.respectTransparency false in
/-- The original simple factor in the associated-root coordinate is the
normalized reflection factor for every nonnegative real parameter. -/
theorem associated_compact_petite_simple_intertwiner_ordinary
    (hV : Module.Finite ℂ V) (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hW : Module.Finite ℂ W) (hμ₀ : IsSmoothFiniteRepresentation (I := I) hW μ₀)
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t) (h4 : r (4 * Real.pi) = 1)
    (hπ : (r Real.pi : G) ∈ A)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlevel₀ : ∀ z, (imaginaryFiniteRepresentationDifferential hW μ₀ hμ₀
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (κ : ℝ)
    (hTwo : (κ = 0 ∧ r (2 * Real.pi) = 1) ∨
      (κ = 1 / 2 ∧ ∀ w : W, μ₀ (r (2 * Real.pi)) w = -w))
    (n : ↥(K ⊓ Subgroup.normalizer A)) (hn : iN n = r (Real.pi / 2))
    (S : ℂ → Module.End ℂ M)
    (hmer : ∀ φ v, MeromorphicOn (fun z ↦ (S z φ) v) univ)
    (hreal : ∀ (s : ℝ), 0 < s → ∀ φ v, (S (s : ℂ) φ) v =
      rankOneMultiplicityIntegral r μ μ₀ κ s φ.toLinearMap v)
 :
    ∀ s : ℝ, 0 ≤ s → ∀ φ v,
      toMeromorphicNFAt (fun z ↦ (S z φ) v)
        (((1 - κ) * s : ℝ) : ℂ) (((1 - κ) * s : ℝ) : ℂ) =
      (normalizedWeylFactor
        (compactMultiplicityRepresentation (μ := μ) (μ₀ := μ₀) rfl
          (QuotientGroup.mk n)) (s : ℂ) φ) v := by
  have hκ : κ = 0 ∨ κ = 1 / 2 := hTwo.imp And.left And.left
  have hne : ((1 - κ : ℝ) : ℂ) ≠ 0 := by
    rcases hκ with h | h <;> rw [h] <;> norm_num
  intro s hs
  have hscale : ((((1 - κ) * s : ℝ) : ℂ) / ((1 - κ : ℝ) : ℂ)) = (s : ℂ) := by
    rw [Complex.ofReal_mul]
    exact mul_div_cancel_left₀ _ hne
  have hden : 1 + (s : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + s ≠ 0 by linarith)
  intro φ v
  let Q := compactMultiplicityRepresentation (μ := μ) (μ₀ := μ₀) rfl
    (QuotientGroup.mk n)
  have hevent := (compact_petite_simple_intertwiner A K μ μ₀ hV hμ hW hμ₀
    r hr h0 hadd h4 hπ hlevel hlevel₀ κ hTwo n hn S hmer hreal).1
      φ v (((1 - κ) * s : ℝ) : ℂ)
  have hp : AnalyticAt ℂ (fun z : ℂ ↦ z / ((1 - κ : ℝ) : ℂ))
      (((1 - κ) * s : ℝ) : ℂ) := analyticAt_id.div_const
  have hregular : AnalyticAt ℂ
      (fun z : ℂ ↦ (normalizedWeylFactor Q (z / ((1 - κ : ℝ) : ℂ)) φ) v)
      (((1 - κ) * s : ℝ) : ℂ) := by
    change AnalyticAt ℂ (fun z : ℂ ↦ (1 + z / ((1 - κ : ℝ) : ℂ))⁻¹ •
      (φ v + (z / ((1 - κ : ℝ) : ℂ)) • (Q φ) v)) _
    exact ((analyticAt_const.add hp).inv (by
      change 1 + ((((1 - κ) * s : ℝ) : ℂ) / ((1 - κ : ℝ) : ℂ)) ≠ 0
      simpa only [hscale] using hden)).smul
      (analyticAt_const.add (hp.smul analyticAt_const))
  have hh := toMeromorphicNFAt_eventuallyEq_nhds_congr hevent
  rw [toMeromorphicNFAt_eq_self.mpr hregular.meromorphicNFAt] at hh
  simpa only [hscale] using hh.eq_of_nhds

set_option backward.isDefEq.respectTransparency false in
/-- The original simple factor in the associated-root coordinate is the
normalized reflection factor for every nonnegative real parameter. -/
theorem associated_compact_petite_simple_intertwiner_ordinary_of_extension
    (hV : Module.Finite ℂ V) (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hW : Module.Finite ℂ W) (hμ₀ : IsSmoothFiniteRepresentation (I := I) hW μ₀)
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t) (h4 : r (4 * Real.pi) = 1)
    (hπ : (r Real.pi : G) ∈ A)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlevel₀ : ∀ z, (imaginaryFiniteRepresentationDifferential hW μ₀ hμ₀
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (κ : ℝ)
    (hTwo : (κ = 0 ∧ r (2 * Real.pi) = 1) ∨
      (κ = 1 / 2 ∧ ∀ w : W, μ₀ (r (2 * Real.pi)) w = -w))
    (n : ↥(K ⊓ Subgroup.normalizer A)) (hn : iN n = r (Real.pi / 2))
    (δ : Representation ℂ ↥(A ⊓ K) W)
    (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)) = δ)
    (S : ℂ → Module.End ℂ (CompactMultiplicity A K δ μ))
    (hmer : ∀ φ v, MeromorphicOn (fun z ↦ (S z φ) v) univ)
    (hreal : ∀ (s : ℝ), 0 < s → ∀ φ v, (S (s : ℂ) φ) v =
      rankOneMultiplicityIntegral r μ μ₀ κ s φ.toLinearMap v)
 :
    ∀ s : ℝ, 0 ≤ s → ∀ φ v,
      toMeromorphicNFAt (fun z ↦ (S z φ) v)
        (((1 - κ) * s : ℝ) : ℂ) (((1 - κ) * s : ℝ) : ℂ) =
      (normalizedWeylFactor
        (compactMultiplicityRepresentation (μ := μ) (μ₀ := μ₀) hδ
          (QuotientGroup.mk n)) (s : ℂ) φ) v := by
  subst δ
  have hκ : κ = 0 ∨ κ = 1 / 2 := hTwo.imp And.left And.left
  have hne : ((1 - κ : ℝ) : ℂ) ≠ 0 := by
    rcases hκ with h | h <;> rw [h] <;> norm_num
  intro s hs
  have hscale : ((((1 - κ) * s : ℝ) : ℂ) / ((1 - κ : ℝ) : ℂ)) = (s : ℂ) := by
    rw [Complex.ofReal_mul]
    exact mul_div_cancel_left₀ _ hne
  have hden : 1 + (s : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + s ≠ 0 by linarith)
  intro φ v
  let Q := compactMultiplicityRepresentation (μ := μ) (μ₀ := μ₀) rfl
    (QuotientGroup.mk n)
  have hevent := (compact_petite_simple_intertwiner A K μ μ₀ hV hμ hW hμ₀
    r hr h0 hadd h4 hπ hlevel hlevel₀ κ hTwo n hn S hmer hreal).1
      φ v (((1 - κ) * s : ℝ) : ℂ)
  have hp : AnalyticAt ℂ (fun z : ℂ ↦ z / ((1 - κ : ℝ) : ℂ))
      (((1 - κ) * s : ℝ) : ℂ) := analyticAt_id.div_const
  have hregular : AnalyticAt ℂ
      (fun z : ℂ ↦ (normalizedWeylFactor Q (z / ((1 - κ : ℝ) : ℂ)) φ) v)
      (((1 - κ) * s : ℝ) : ℂ) := by
    change AnalyticAt ℂ (fun z : ℂ ↦ (1 + z / ((1 - κ : ℝ) : ℂ))⁻¹ •
      (φ v + (z / ((1 - κ : ℝ) : ℂ)) • (Q φ) v)) _
    exact ((analyticAt_const.add hp).inv (by
      change 1 + ((((1 - κ) * s : ℝ) : ℂ) / ((1 - κ : ℝ) : ℂ)) ≠ 0
      simpa only [hscale] using hden)).smul
      (analyticAt_const.add (hp.smul analyticAt_const))
  have hh := toMeromorphicNFAt_eventuallyEq_nhds_congr hevent
  rw [toMeromorphicNFAt_eq_self.mpr hregular.meromorphicNFAt] at hh
  simpa only [hscale] using hh.eq_of_nhds

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.associated_compact_petite_simple_intertwiner

#print axioms Langlands.RealCoveringGroups.associated_compact_petite_simple_intertwiner_ordinary

#print axioms Langlands.RealCoveringGroups.associated_compact_petite_simple_intertwiner_ordinary_of_extension

import LanglandsLean.RepresentationTheory.HarishChandra.Integrals.ParabolicIntegrals
import Mathlib.MeasureTheory.Group.Prod

/-! # The Haar measure product for a parabolic triple -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {A B U : Type*} [Group A] [Group B] [Group U]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace U]
  [MeasurableMul₂ A] [MeasurableMul₂ B] [MeasurableMul₂ U] [MeasurableInv A] [MeasurableInv B]
  (i : A →* U) (j : B →* U) (d : B × A ≃ᵐ U)
  (hd : ∀ b a, d (b, a) = i a * (j b)⁻¹)
  (μ : Measure A) (ν : Measure B) (ξ : Measure U)
  [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ξ]
  [IsMulLeftInvariant μ] [IsMulLeftInvariant ν]
  [IsMulLeftInvariant ξ] [IsMulRightInvariant ξ]
  {S : Set (B × A)} (h₀ : (ν.prod μ) S ≠ 0) (hf : (ν.prod μ) S ≠ ∞)
  (hn : (ξ.map d.symm) S = (ν.prod μ) S)

include hd h₀ hf hn

/-- The product coordinates intertwine the two-sided action on the
integration group with left translation on the product. It suffices
to match the normalization on one set of finite positive measure.

Blueprint: unitary_shimura.integration_measures
-/
theorem haar_product : (ν.prod μ).map d = ξ := by
  have : MeasurableMul₂ (B × A) :=
    ⟨(measurable_fst.fst.mul measurable_snd.fst).prodMk
      (measurable_fst.snd.mul measurable_snd.snd)⟩
  have : MeasurableInv (B × A) :=
    ⟨measurable_fst.inv.prodMk measurable_snd.inv⟩
  have : SigmaFinite (ξ.map d.symm) := d.symm.sigmaFinite_map
  have : IsMulLeftInvariant (ξ.map d.symm) := by
    constructor
    rintro ⟨b, a⟩
    have he : ((⟨b, a⟩ : B × A) * ·) ∘ d.symm =
        d.symm ∘ ((i a * ·) ∘ (· * (j b)⁻¹)) := by
      funext x
      obtain ⟨⟨y, z⟩, rfl⟩ := d.surjective x
      apply d.injective
      simp only [Function.comp_apply, d.symm_apply_apply, d.apply_symm_apply,
        Prod.mk_mul_mk]
      simp only [hd, map_mul, mul_inv_rev, mul_assoc]
    rw [Measure.map_map (measurable_const_mul _) d.symm.measurable, he,
      ← Measure.map_map d.symm.measurable ((measurable_const_mul _).comp (measurable_mul_const _)),
      ← Measure.map_map (measurable_const_mul _) (measurable_mul_const _),
      map_mul_right_eq_self, map_mul_left_eq_self]
  have he := measure_eq_div_smul (ξ.map d.symm) (ν.prod μ) h₀ hf
  rw [hn, ENNReal.div_self h₀ hf, one_smul] at he
  rw [← he, d.map_map_symm]

/-- In the ambient group this is the product law for the measures
occurring in the integral formula for two successive operators.

Blueprint: unitary_shimura.integration_measures
-/
theorem subgroup_product {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [IsInvInvariant ν] (k : U →* G) (hk : Measurable k)
    (hi : Measurable i) (hj : Measurable j) :
    ((ν.map (k ∘ j)).prod (μ.map (k ∘ i))).map (fun p : G × G ↦ p.2 * p.1) = ξ.map k := by
  have he := haar_product i j d hd μ ν ξ h₀ hf hn
  let t := Prod.map (Inv.inv : B → B) (id : A → A)
  have ht : Measurable t := measurable_inv.prodMap measurable_id
  have hm : (ν.prod μ).map t = ν.prod μ := by
    unfold t
    rw [← Measure.map_prod_map ν μ measurable_inv measurable_id, map_inv_eq_self, Measure.map_id]
  have hmul : Measurable (fun p : G × G ↦ p.2 * p.1) := measurable_snd.mul measurable_fst
  rw [Measure.map_prod_map ν μ (hk.comp hj) (hk.comp hi),
    Measure.map_map hmul ((hk.comp hj).prodMap (hk.comp hi))]
  conv_rhs =>
    rw [← he, ← hm, Measure.map_map d.measurable ht,
      Measure.map_map hk (d.measurable.comp ht)]
  congr 1
  funext p
  simp [t, hd]

end Langlands.RealCoveringGroups.StandardIntegral

import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactChart
import Mathlib.RepresentationTheory.Coinduced

/-! # The translated section pairing in two systems of coordinates -/

noncomputable section

open MeasureTheory Representation
open scoped ENNReal

namespace Langlands.RealCoveringGroups

variable {R X N G L V W S : Type*} [Group R] [Group G] [Group L]
  [AddCommGroup S] [Module ℂ S] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {i : L →* G} {σ : Representation ℂ L S} {δ : Representation ℂ L (Module.Dual ℂ S)}
  (Φ : V →ₗ[ℂ] coindV i σ) (Ψ : W →ₗ[ℂ] coindV i δ)
  (j : R →* G) (A : ℝ → G)

/-- The bilinear pairing of the two sections with the first translated
on the right along the split direction.

Blueprint: unitary_shimura.translated_sections
-/
def translated_sections : V →ₗ[ℂ] W →ₗ[ℂ] ℝ → R → ℂ :=
  LinearMap.mk₂ ℂ (fun v f t k ↦ (Ψ f).val (j k) ((Φ v).val (j k * A t)))
    (fun v v' f ↦ funext fun t ↦ funext fun k ↦ by
      rw [map_add]; exact map_add ((Ψ f).val (j k)) _ _)
    (fun c v f ↦ funext fun t ↦ funext fun k ↦ by
      rw [map_smul]; exact map_smul ((Ψ f).val (j k)) c _)
    (fun v f f' ↦ funext fun t ↦ funext fun k ↦ by rw [map_add]; rfl)
    (fun c v f ↦ funext fun t ↦ funext fun k ↦ by rw [map_smul]; rfl)

variable [TopologicalSpace R] [MeasurableSpace R] [OpensMeasurableSpace R]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace N] [MeasurableSpace N] [OpensMeasurableSpace N]
  (p : R → X) (hp : Topology.IsQuotientMap p) (κ : N → X) (hκ : Continuous κ)
  (dk : Measure R) [IsFiniteMeasure dk] (μ : Measure N)
  (w : N → ℝ≥0∞) (hw : Measurable w) (hf : ∀ᵐ n ∂μ, w n < ∞)
  (hm : dk.map p = (μ.withDensity w).map κ)
  (d : L → ℂ) (hd : ∀ y ξ x, δ y ξ (σ y x) = d y * ξ x)
  (hK : ∀ k l, p k = p l → ∃ y, j k = i y * j l ∧ d y = 1)
  (ι : N → G) (hN : ∀ n, ∃ k y, p k = κ n ∧ ι n = i y * j k ∧ d y = ((w n).toReal : ℂ))

include hp hκ hw hf hm hd hK hN

set_option maxHeartbeats 550000 in
/-- The Jacobian of the open cell is precisely the scalar in the
transformation of a pair of normalized sections.

Blueprint: unitary_shimura.translated_sections
-/
theorem translated_integral (v : V) (f : W) (t : ℝ)
    (hc : Continuous (translated_sections Φ Ψ j A v f t)) :
    let b := fun n ↦ (Ψ f).val (ι n) ((Φ v).val (ι n * A t))
    Measurable b ∧ Integrable b μ ∧ (∫ k, translated_sections Φ Ψ j A v f t k ∂dk) =
      ∫ n, b n ∂μ := by
  let Y := translated_sections Φ Ψ j A v f t
  have hc' (y : L) (k : R) : (Ψ f).val (i y * j k) ((Φ v).val (i y * j k * A t)) =
      d y * Y k := by
    rw [mul_assoc, (Ψ f).property, (Φ v).property, hd]
    rfl
  have he (k l) (h : p k = p l) : Y k = Y l := by
    obtain ⟨y, hy, hy'⟩ := hK k l h
    change (Ψ f).val (j k) ((Φ v).val (j k * A t)) = Y l
    rw [hy, hc', hy', one_mul]
  let b := fun n ↦ (Ψ f).val (ι n) ((Φ v).val (ι n * A t))
  have hb (n k) (hk : p k = κ n) : b n = (w n).toReal • Y k := by
    obtain ⟨l, y, hl, hy, hy'⟩ := hN n
    unfold b
    rw [hy, hc', hy', he l k (hl.trans hk.symm), Complex.real_smul]
  refine ⟨?_, compact_chart p hp κ hκ dk μ w hw hf hm Y hc he b (Filter.Eventually.of_forall hb)⟩
  obtain ⟨s, hs⟩ := hp.surjective.hasRightInverse
  have heq : (Y ∘ s) ∘ p = Y := funext fun k ↦ he _ _ (hs (p k))
  have ht : Continuous (Y ∘ s) := hp.continuous_iff.mpr (heq.symm ▸ hc)
  have hb' : b = fun n ↦ (w n).toReal • (Y ∘ s) (κ n) := funext fun n ↦ hb n _ (hs _)
  change Measurable b
  rw [hb']
  exact hw.ennreal_toReal.smul (ht.comp hκ).measurable

end Langlands.RealCoveringGroups

namespace Langlands.RealCoveringGroups

variable {N G S : Type*} [MeasurableSpace N] [Group G] [AddCommGroup S] [Module ℂ S]

/-- Measurability after contraction follows from ordinary translation.

Blueprint: unitary_shimura.translated_sections
-/
theorem contracted_measurable {μ : Measure N} (ι : N → G) (a : G) (c : N → N)
    (Φ : G → S) (Ψ : G → Module.Dual ℂ S)
    (hc : AEMeasurable c μ) (ha : ∀ n, ι (c n) * a = a * ι n)
    {z : ℂ} (hz : z ≠ 0) (hΦ : ∀ n, Φ (a * ι n) = z • Φ (ι n))
    (hm : Measurable (fun n ↦ Ψ (ι n) (Φ (ι n * a)))) :
    AEStronglyMeasurable (fun n ↦ Ψ (ι (c n)) (Φ (ι n))) μ := by
  have he : (fun n ↦ Ψ (ι (c n)) (Φ (ι n))) =
      fun n ↦ z⁻¹ * Ψ (ι (c n)) (Φ (ι (c n) * a)) := by
    funext n
    rw [ha, hΦ, map_smul, smul_eq_mul, inv_mul_cancel_left₀ hz]
  rw [he]
  exact (hm.comp_aemeasurable hc).aestronglyMeasurable.const_mul _

end Langlands.RealCoveringGroups

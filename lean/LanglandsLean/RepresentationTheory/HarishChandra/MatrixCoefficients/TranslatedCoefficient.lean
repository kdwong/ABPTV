import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.TranslatedSections
import LanglandsLean.RepresentationTheory.HarishChandra.Integrals.AnalyticAlong
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactHaar

/-! # The analytic coefficient from normalized sections -/

noncomputable section

open scoped TensorProduct
open MeasureTheory Representation
open scoped ENNReal

namespace Langlands.RealCoveringGroups

variable {R X N G L V W S : Type*} [Group R] [Group G] [Group L]
  [AddCommGroup S] [Module ℂ S] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {i : L →* G} {σ : Representation ℂ L S} {δ : Representation ℂ L (Module.Dual ℂ S)}
  (Φ : V →ₗ[ℂ] coindV i σ) (Ψ : W →ₗ[ℂ] coindV i δ)
  (j : R →* G) (A : ℝ → G)

variable [TopologicalSpace R] [CompactSpace R] [MeasurableSpace R] [MeasurableMul R] [OpensMeasurableSpace R]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace N] [MeasurableSpace N] [OpensMeasurableSpace N]
  (p : R → X) (hp : Topology.IsQuotientMap p) (κ : N → X) (hκ : Continuous κ)
  (dk : Measure R) [IsProbabilityMeasure dk] [Measure.IsMulRightInvariant dk] (μ : Measure N)
  (w : N → ℝ≥0∞) (hw : Measurable w) (hf : ∀ᵐ n ∂μ, w n < ∞)
  (hm : dk.map p = (μ.withDensity w).map κ)
  (d : L → ℂ) (hd : ∀ y ξ x, δ y ξ (σ y x) = d y * ξ x)
  (hK : ∀ k l, p k = p l → ∃ y, j k = i y * j l ∧ d y = 1)
  (ι : N → G) (hN : ∀ n, ∃ k y, p k = κ n ∧ ι n = i y * j k ∧ d y = ((w n).toReal : ℂ))

variable {K : Type*} [Group K] {D : ComplexAffineGroup K}
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W}

include hp hκ hw hf hm hd hK hN in
set_option maxHeartbeats 650000 in
/-- From an analytic family of translated sections one obtains the
open cell expression for the analytic coefficient on the finite vectors.

Blueprint: unitary_shimura.translated_coefficient
-/
theorem translated_coefficient (hD : D.IsReductive) (u : R →* K) (hdense : D.Dense u)
    (hc : ∀ f, D.Regular f → Continuous (f ∘ u))
    (ht : D.IsRational τ) (hr : D.IsRational ρ)
    (B Q : W →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hi : ∀ k f v, B (τ k f) (ρ k v) = B f v)
    (hz : ∀ z ∈ (τ.tprod ρ).invariants, TensorProduct.lift B z = TensorProduct.lift Q z)
    (h₀ : ∀ v f k, translated_sections Φ Ψ j A v f 0 k = Q (τ (u k) f) (ρ (u k) v))
    (T : Module.End ℂ V) (han : ∀ f, AnalyticAlong T (fun v ↦ translated_sections Φ Ψ j A v f)) :
    ∃ m : V →ₗ[ℂ] W →ₗ[ℂ] ℝ → ℂ, IsAnalyticCoefficient T B.flip m ∧
      ∀ v f t, Measurable (fun n ↦ (Ψ f).val (ι n) ((Φ v).val (ι n * A t))) ∧
        m v f t = ∫ n, (Ψ f).val (ι n) ((Φ v).val (ι n * A t)) ∂μ := by
  let C := translated_sections Φ Ψ j A
  have he (v f) : (∫ k, C v f 0 k ∂dk) = B.flip v f := by
    unfold C
    simp_rw [h₀]
    exact (compact_haar_pairing hD u hdense hc dk ht hr B Q hi hz f v).symm
  obtain ⟨m, ha, h⟩ := AnalyticAlong.of_integral dk B.flip C han he
  refine ⟨m, ha, fun v f t ↦ ?_⟩
  have eq := translated_integral Φ Ψ j A p hp κ hκ dk μ w hw hf hm d hd hK ι hN v f t
    ((han f).continuous v t)
  exact ⟨eq.1, (h v f t).trans eq.2.2⟩

/-- Change the second argument by a linear map, for example the
inverse of the canonical identification of the dual induction.

Blueprint: unitary_shimura.translated_coefficient
-/
theorem IsAnalyticCoefficient.change_right {F : Type*} [AddCommGroup F] [Module ℂ F]
    {T : Module.End ℂ V} {B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ} {m : V →ₗ[ℂ] W →ₗ[ℂ] ℝ → ℂ}
    (h : IsAnalyticCoefficient T B m) (b : F →ₗ[ℂ] W) :
    IsAnalyticCoefficient T (B.flip.comp b).flip (m.flip.comp b).flip :=
  ⟨fun v f ↦ h.analytic v (b f), fun v f ↦ h.zero v (b f), fun v f ↦ h.diff v (b f)⟩

end Langlands.RealCoveringGroups

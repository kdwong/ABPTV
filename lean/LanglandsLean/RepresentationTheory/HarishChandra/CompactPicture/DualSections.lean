import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.TranslatedCoefficient

/-! # The coefficient of the algebraic contragredient -/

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
/-- Transport the integral through the pairing of the two dual induced
modules, using only its restriction to the compact invariants.

Blueprint: unitary_shimura.dual_sections
-/
theorem dual_sections (hD : D.IsReductive) (u : R →* K) (hdense : D.Dense u)
    (hc : ∀ f, D.Regular f → Continuous (f ∘ u))
    (ht : D.IsRational τ) (hr : D.IsRational ρ)
    (F : Submodule ℂ (Module.Dual ℂ V)) (b : W ≃ₗ[ℂ] F)
    (hi : ∀ k f, (b (τ k f)).val = ρ.dual k (b f).val)
    (q : V →ₗ[ℂ] S) (q' : W →ₗ[ℂ] Module.Dual ℂ S)
    (hz : ∀ R₁ : Module.Dual ℂ (W ⊗[ℂ] V),
        (∀ f v, R₁ (f ⊗ₜ[ℂ] v) = q' f (q v)) →
          ∀ z ∈ (τ.tprod ρ).invariants,
            TensorProduct.lift (F.subtype.comp b.toLinearMap) z = R₁ z)
    (hA : A 0 = 1) (hΦ : ∀ v k, (Φ v).val (j k) = q (ρ (u k) v))
    (hΨ : ∀ f k, (Ψ f).val (j k) = q' (τ (u k) f))
    (T : Module.End ℂ V) (han : ∀ f, AnalyticAlong T (fun v ↦ translated_sections Φ Ψ j A v f)) :
    ∃ m : V →ₗ[ℂ] F →ₗ[ℂ] ℝ → ℂ, IsAnalyticCoefficient T F.subtype.flip m ∧
      ∀ v f t, Measurable (fun n ↦ (Ψ (b.symm f)).val (ι n) ((Φ v).val (ι n * A t))) ∧
        m v f t = ∫ n, (Ψ (b.symm f)).val (ι n) ((Φ v).val (ι n * A t)) ∂μ := by
  let B := F.subtype.comp b.toLinearMap
  let Q : W →ₗ[ℂ] V →ₗ[ℂ] ℂ := (q.dualMap).comp q'
  have hinv (k f v) : B (τ k f) (ρ k v) = B f v := by
    change (b (τ k f)).val (ρ k v) = (b f).val v
    rw [hi]
    change (b f).val (ρ k⁻¹ (ρ k v)) = _
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have he (v f k) : translated_sections Φ Ψ j A v f 0 k = Q (τ (u k) f) (ρ (u k) v) := by
    change (Ψ f).val (j k) ((Φ v).val (j k * A 0)) = _
    rw [hA, mul_one, hΦ, hΨ]
    rfl
  obtain ⟨m, ha, hm'⟩ := translated_coefficient Φ Ψ j A p hp κ hκ dk μ w hw hf hm
    d hd hK ι hN hD u hdense hc ht hr B Q hinv
    (hz (TensorProduct.lift Q) (fun _ _ ↦ rfl)) he T han
  have h := ha.change_right b.symm.toLinearMap
  have hb : (B.flip.flip.comp b.symm.toLinearMap).flip = F.subtype.flip := by
    refine LinearMap.ext fun v ↦ LinearMap.ext fun f ↦ ?_
    change (b (b.symm f)).val v = f.val v
    rw [b.apply_symm_apply]
  rw [hb] at h
  exact ⟨_, h, fun v f t ↦ hm' v (b.symm f) t⟩

end Langlands.RealCoveringGroups

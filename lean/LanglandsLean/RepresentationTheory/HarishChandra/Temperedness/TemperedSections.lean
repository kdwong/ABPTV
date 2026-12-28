import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.WeakCoefficients
import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.SectionBound

/-! # The section estimate for arbitrary tempered inducing representations -/

noncomputable section

open MeasureTheory Filter Representation
open scoped ENNReal

namespace Langlands.RealCoveringGroups.Iwasawa

variable {R N G L V W S : Type*} [Group R] [Group G] [Group L]
  [AddCommGroup S] [Module ℂ S] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {i : L →* G} {σ : Representation ℂ L S} {δ : Representation ℂ L (Module.Dual ℂ S)}
  (Φ : V →ₗ[ℂ] coindV i σ) (Ψ : W →ₗ[ℂ] coindV i δ)
  (j : R →* G)

variable {K : Type*} [Group K] [TopologicalSpace R] [CompactSpace R] [MeasurableSpace N]
  {D : ComplexAffineGroup K} {ρ : Representation ℂ K V} {τ : Representation ℂ K W}

variable {M U α E F : Type*} [Group M] [One U] [MeasurableSpace U] [Fintype α]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

set_option maxHeartbeats 900000 in
/-- The weak inequality for individual finite Levi coefficients together
with scalar Iwasawa estimates gives the full uniform section estimate.

Blueprint: unitary_shimura.tempered_sections
-/
theorem tempered_sections (du : Measure U) [IsFiniteMeasure du] (μ : Measure N) [SigmaFinite μ]
    (act : U → N → N) (hm : Measurable (fun x : U × N ↦ act x.1 x.2))
    (hp : ∀ u, MeasurePreserving (act u) μ μ) (h1 : ∀ n, act 1 n = n)
    (m : N → M) (J : U → M → ℝ) (Ξ : M → ℝ)
    (hs : ∀ a b, Ξ (b⁻¹ * a) = ∫ u, Real.exp (J u a + J u b) ∂du)
    (H : N → α → ℝ) (hH : ∀ i, Measurable (fun n ↦ H n i))
    (ρ₀ ν₀ : α → ℝ) (hρ : ∀ i, 0 < ρ₀ i) (hν : ∀ i, 0 ≤ ν₀ i)
    (R₀ L₀ : N → ℝ) (hR : ∀ u n, ∑ i, ρ₀ i * H (act u n) i = R₀ n + J u (m n))
    (hL : ∀ u n, ∑ i, ν₀ i * H (act u n) i = L₀ n)
    (c : ℝ → N → N)
    (hc : ∀ t : ℝ, 0 ≤ t → ∀ n u i,
      H (act u n) i ≤ H (act u (c t n)) i ∧ H (act u (c t n)) i ≤ 0)
    (hg : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Integrable (fun n ↦ Real.exp (∑ i, (ρ₀ i + δ * ν₀ i) * H n i)) μ)
    (ℓ : M → ℝ) (hℓ : ∀ x, 0 ≤ ℓ x) (hsub : ∀ x y, ℓ (y⁻¹ * x) ≤ ℓ y + ℓ x)
    {B : ℝ} (hB : 0 ≤ B) (hlog : ∀ n, ℓ (m n) ≤ B * (1 - L₀ n))
    (z z' : N → ℂ) (hz : ∀ n, ‖z n‖ = Real.exp (R₀ n + L₀ n))
    (hz' : ∀ n, ‖z' n‖ = Real.exp (R₀ n - L₀ n))
    (u : R → K) (hu : ∀ f, D.Regular f → Continuous (f ∘ u))
    (hr : D.IsRational ρ) (ht : D.IsRational τ)
    (ι : N → G) (y : N → L) (hy : ∀ n, ∃ k, ι n = i (y n) * j k)
    (ιE : E →ₗ[ℂ] S) (Λ : F →ₗ[ℂ] Module.Dual ℂ S)
    (q : V →ₗ[ℂ] E) (q' : W →ₗ[ℂ] F)
    (hΦ : ∀ v k, (Φ v).val (j k) = ιE (q (ρ (u k) v)))
    (hΨ : ∀ f k, (Ψ f).val (j k) = Λ (q' (τ (u k) f)))
    (π : Representation ℂ M S)
    (hσ : ∀ n x, σ (y n) (ιE x) = z n • π (m n) (ιE x))
    (hδ : ∀ n ξ s, δ (y n) (Λ ξ) s = z' n * Λ ξ (π (m n)⁻¹ s))
    (hweak : ∀ x ξ, ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ a,
      ‖Λ ξ (π a (ιE x))‖ ≤ C * (1 + ℓ a)^d * Ξ a)
    (v : V) (f : W) :
    ∃ b : N → ℝ, Integrable b μ ∧
      ∀ᶠ t in atTop, ∀ᵐ n ∂μ, ‖(Ψ f).val (ι (c t n)) ((Φ v).val (ι n))‖ ≤ b n := by
  refine section_bound Φ Ψ j μ u hu hr ht (ιE.comp q) (Λ.comp q') hΦ hΨ ι c y hy ?_ v f
  intro x w
  obtain ⟨C, hC, d, hd⟩ := hweak (q x) (q' w)
  let F₀ := fun a ↦ Λ (q' w) (π a (ιE (q x)))
  obtain ⟨b, hb, h⟩ := weak_coefficient du μ act hm hp h1 m J Ξ hs H hH ρ₀ ν₀ hρ hν
    R₀ L₀ hR hL c hc hg ℓ hℓ hsub hB hlog z z' hz hz' F₀ hC d hd
  refine ⟨b, hb, ?_⟩
  filter_upwards [h] with t ht
  filter_upwards [ht] with n hn
  simp only [LinearMap.comp_apply, hσ, hδ, map_smul, smul_eq_mul]
  rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, mul_comm (z' _)]
  exact hn

end Langlands.RealCoveringGroups.Iwasawa

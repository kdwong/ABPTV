import LanglandsLean.RepresentationTheory.HarishChandra.Integrals.CompactBound
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.TranslatedSections

/-! # A common majorant for a pair of sections -/

noncomputable section

open MeasureTheory Filter Representation
open scoped ENNReal

namespace Langlands.RealCoveringGroups

variable {R N G L V W S : Type*} [Group R] [Group G] [Group L]
  [AddCommGroup S] [Module ℂ S] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {i : L →* G} {σ : Representation ℂ L S} {δ : Representation ℂ L (Module.Dual ℂ S)}
  (Φ : V →ₗ[ℂ] coindV i σ) (Ψ : W →ₗ[ℂ] coindV i δ)
  (j : R →* G)

variable {K : Type*} [Group K] [TopologicalSpace R] [CompactSpace R] [MeasurableSpace N]
  {D : ComplexAffineGroup K} {ρ : Representation ℂ K V} {τ : Representation ℂ K W}

/-- The section bound requires only estimates with fixed values in the
two inducing representations.

Blueprint: unitary_shimura.section_bound
-/
theorem section_bound (μ : Measure N) (u : R → K) (hc : ∀ f, D.Regular f → Continuous (f ∘ u))
    (hr : D.IsRational ρ) (ht : D.IsRational τ)
    (q : V →ₗ[ℂ] S) (q' : W →ₗ[ℂ] Module.Dual ℂ S)
    (hΦ : ∀ v k, (Φ v).val (j k) = q (ρ (u k) v))
    (hΨ : ∀ f k, (Ψ f).val (j k) = q' (τ (u k) f))
    (ι : N → G) (c : ℝ → N → N) (y : N → L)
    (hy : ∀ n, ∃ k, ι n = i (y n) * j k)
    (hb : ∀ v f, ∃ b : N → ℝ, Integrable b μ ∧
      ∀ᶠ t in atTop, ∀ᵐ n ∂μ, ‖δ (y (c t n)) (q' f) (σ (y n) (q v))‖ ≤ b n)
    (v : V) (f : W) :
    ∃ b : N → ℝ, Integrable b μ ∧
      ∀ᶠ t in atTop, ∀ᵐ n ∂μ, ‖(Ψ f).val (ι (c t n)) ((Φ v).val (ι n))‖ ≤ b n := by
  choose k hk using hy
  let T := fun t n ↦ (((σ (y n)).comp q).dualMap.comp ((δ (y (c t n))).comp q')).flip
  obtain ⟨b, h, hd⟩ := compact_pair_bound μ u hc hr ht T hb v f (fun _ n ↦ k n)
    (fun t n ↦ k (c t n))
  refine ⟨b, h, ?_⟩
  filter_upwards [hd] with t ht
  filter_upwards [ht] with n hn
  rw [hk (c t n), hk n, (Φ v).property, (Ψ f).property, hΦ, hΨ]
  exact hn

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.HarishChandra.Integrals.ParabolicIntegrals

/-! # Extension of the weak integral from the identity -/

noncomputable section

open MeasureTheory Representation
open scoped ENNReal

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {D K G L N Λ U V W : Type*} [Monoid D] [Group G] [Group N] [Group L]
  [Group K] [TopologicalSpace Λ] [MeasurableSpace N] [MeasurableSpace G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ D V} {τ : Representation ℂ D W}

set_option maxHeartbeats 750000 in
/-- The opposite integral identity at the identity on a dense space of
tests implies the integral formula on the real group. Only the compact
group acts on the two spaces of finite vectors in this argument.

Blueprint: unitary_shimura.opposite_integral
-/
theorem of_opposite (A : π.IntertwiningMap τ)
    (F : V → G → Λ → ℂ) (J : W → G → Λ → ℂ)
    (ι : N →* G) (j : L →* G) (κ : K →* G) (k : K → D)
    (μ : Measure N) (hc : AEMeasurable ι μ)
    (hG : ∀ x : G, ∃ n l u, x = ι n * j l * κ u)
    (γ : L → N → N) (hγ : ∀ y l, ι y * j l = j l * ι (γ l y))
    (d : L → ℝ≥0∞) (hd : ∀ l, d l ≠ ∞)
    (hm : ∀ n l, AEMeasurable (fun y ↦ γ l (y * n)) μ)
    (hμ : ∀ n l, μ.map (fun y ↦ γ l (y * n)) = d l • μ)
    (c : L → ℂ) (t : L → Λ → Λ)
    (hF : ∀ v l x u a, F v (j l * x * κ u) a = c l * F (π (k u) v) x (t l a))
    (hJ : ∀ w n l u a, J w (ι n * j l * κ u) a =
      c l * ((d l).toReal : ℂ) * J (τ (k u) w) 1 (t l a))
    (hf : ∀ v x a, AEStronglyMeasurable (fun y ↦ F v (y * x) a) (μ.map ι))
    (ha : ∀ v a, Integrable (fun y ↦ F v (ι y) a) μ)
    (hi : ∀ v, Continuous (fun a ↦ ∫ y, F v (ι y) a ∂μ))
    (hj : ∀ w, Continuous (J w 1))
    (e : U → Λ) (he : DenseRange e)
    (h : ∀ v f, J (A v) 1 (e f) = ∫ y, F v (ι y) (e f) ∂μ) :
    StandardIntegral F J (μ.map ι) A := by
  have h₀ (v : V) : J (A v) 1 = fun a ↦ ∫ y, F v (ι y) a ∂μ :=
    he.equalizer (hj _) (hi _) (funext (h v))
  intro v x a
  obtain ⟨n, l, u, rfl⟩ := hG x
  let f := fun y ↦ F (π (k u) v) (ι y) (t l a)
  have heq : (fun y ↦ F v (ι y * (ι n * j l * κ u)) a) =
      (fun y ↦ c l * f (γ l (y * n))) := by
    funext y
    rw [← mul_assoc, ← mul_assoc, ← map_mul, hγ, hF]
  have hint : Integrable f (μ.map (fun y ↦ γ l (y * n))) := by
    rw [hμ]
    exact (ha _ _).smul_measure (hd l)
  constructor
  · apply (integrable_map_measure (hf _ _ _) hc).mpr
    change Integrable (fun y ↦ F v (ι y * (ι n * j l * κ u)) a) μ
    rw [heq]
    exact (hint.comp_aemeasurable (hm n l)).const_mul _
  · rw [integral_map hc (hf _ _ _), heq, integral_const_mul, ← integral_map (hm n l)
      hint.aestronglyMeasurable, hμ, integral_smul_measure, hJ, ← A.isIntertwining, h₀]
    rw [mul_assoc, Complex.real_smul]

end Langlands.RealCoveringGroups.StandardIntegral

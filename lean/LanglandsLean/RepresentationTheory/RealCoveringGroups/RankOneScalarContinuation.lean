import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneFourierScalars
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Meromorphic continuation of the rank-one Fourier ratios

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The finite product constructs the continuation of the normalized integral.
The identity principle is proved from the positive real values. Since
meromorphic functions may be altered at isolated points, uniqueness means
equality on a punctured neighborhood of every point. At points where both
functions are continuous, it also gives equality of ordinary values.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace Langlands.RealCoveringGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The finite rank-one products are meromorphic on the entire complex plane.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem rankOneScalarProduct_meromorphic (a : ℂ) (n : ℕ) :
    MeromorphicOn (fun z : ℂ ↦ rankOneScalarProduct a z n) univ := by
  unfold rankOneScalarProduct
  apply MeromorphicOn.fun_prod
  intro j _
  exact ((MeromorphicOn.const (a + 2 * (j : ℂ))).sub MeromorphicOn.id).div
    ((MeromorphicOn.const (a + 2 * (j : ℂ))).add MeromorphicOn.id)

private theorem frequently_eq_of_positive_real
    {f g : ℂ → E} (h : ∀ s : ℝ, 0 < s → f (s : ℂ) = g (s : ℂ)) :
    ∃ᶠ z in 𝓝[≠] (1 : ℂ), f z = g z := by
  let u (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have huc : Tendsto (fun n ↦ (u n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hu
  have hu_ne (n : ℕ) : (u n : ℂ) ≠ 1 := by
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    intro he
    have hr := congrArg Complex.re he
    change u n = 1 at hr
    dsimp [u] at hr
    linarith
  have hune : Tendsto (fun n ↦ (u n : ℂ)) atTop (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨huc, Eventually.of_forall hu_ne⟩
  apply hune.frequently
  apply Eventually.frequently
  exact Eventually.of_forall fun n ↦ h (u n) (by dsimp [u]; positivity)

/-- Positive real agreement determines a meromorphic continuation up to its isolated values.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem meromorphic_eventuallyEq_of_positive_real
    {f g : ℂ → E} (hf : MeromorphicOn f univ) (hg : MeromorphicOn g univ)
    (h : ∀ s : ℝ, 0 < s → f (s : ℂ) = g (s : ℂ)) :
    ∀ z : ℂ, f =ᶠ[𝓝[≠] z] g := by
  have h₁ := ((hf 1 (mem_univ _)).frequently_eq_iff_eventuallyEq
    (hg 1 (mem_univ _))).mp (frequently_eq_of_positive_real h)
  have ho : meromorphicOrderAt (fun z ↦ f z - g z) 1 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [h₁] with z hz
    exact sub_eq_zero.mpr hz
  intro z
  have hz : meromorphicOrderAt (fun z ↦ f z - g z) z = ⊤ := by
    by_contra hne
    have ht := (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (mem_univ z) (mem_univ (1 : ℂ)) hne
    exact ht ho
  have he := meromorphicOrderAt_eq_top_iff.mp hz
  filter_upwards [he] with w hw
  exact sub_eq_zero.mp hw

/-- Equality of meromorphic continuations implies equality at ordinary continuous values.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem meromorphic_eq_of_positive_real
    {f g : ℂ → E} (hf : MeromorphicOn f univ) (hg : MeromorphicOn g univ)
    (h : ∀ s : ℝ, 0 < s → f (s : ℂ) = g (s : ℂ))
    {z : ℂ} (hfz : ContinuousAt f z) (hgz : ContinuousAt g z) : f z = g z := by
  exact tendsto_nhds_unique_of_eventuallyEq
    (hfz.tendsto.mono_left nhdsWithin_le_nhds)
    (hgz.tendsto.mono_left nhdsWithin_le_nhds)
    (meromorphic_eventuallyEq_of_positive_real hf hg h z)

/-- The actual integral ratios possess the meromorphic continuation computed in Lemma 13.13.
Its values on the positive real axis and its uniqueness are proved.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem exists_meromorphic_rankOne_fourier_ratio {κ : ℝ} (hκ : |κ| < 1) (n : ℕ) :
    ∃ f : ℂ → ℂ, MeromorphicOn f univ ∧
      (∀ s : ℝ, 0 < s → f (s : ℂ) =
        realSineKernelFourierMoment s (κ + 2 * (n : ℝ)) /
          realSineKernelFourierMoment s κ) ∧
      (∀ z : ℂ, f z = rankOneScalarProduct ((1 + κ : ℝ) : ℂ) z n) ∧
      ∀ g : ℂ → ℂ, MeromorphicOn g univ →
        (∀ s : ℝ, 0 < s → g (s : ℂ) =
          realSineKernelFourierMoment s (κ + 2 * (n : ℝ)) /
            realSineKernelFourierMoment s κ) →
        ∀ z : ℂ, g =ᶠ[𝓝[≠] z] f := by
  let f (z : ℂ) := rankOneScalarProduct ((1 + κ : ℝ) : ℂ) z n
  have hf : MeromorphicOn f univ := rankOneScalarProduct_meromorphic _ n
  have hreal (s : ℝ) (hs : 0 < s) : f (s : ℂ) =
      realSineKernelFourierMoment s (κ + 2 * (n : ℝ)) /
        realSineKernelFourierMoment s κ :=
    (realSineKernelFourierMoment_normalized hs hκ n).symm
  refine ⟨f, hf, hreal, fun _ ↦ rfl, ?_⟩
  intro g hg hgreal
  apply meromorphic_eventuallyEq_of_positive_real hg hf
  intro s hs
  exact (hgreal s hs).trans (hreal s hs).symm

end Langlands.RealCoveringGroups

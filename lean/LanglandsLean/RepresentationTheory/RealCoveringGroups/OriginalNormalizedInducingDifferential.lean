import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInducingManifoldDerivative

/-!
# The original normalized left inducing differential

Differentiate the actual original left covariance at the actual identity
of the original inducing subgroup, then apply the actual inclusion chain
rule. The same original logarithm, half-sum, parameter and inducing
function occur in the conclusion at every original group point.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance originalInducingDifferentialRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

section OriginalInducing

variable {E H EB HB G A M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [Group M] (B K : Subgroup G) (IB : ModelWithCorners ℝ EB HB)
  [ChartedSpace HB B] [LieGroup IB ∞ B]
  (hB : ContMDiff IB I ∞ (B.subtype : B → G))
  (m : B →* M) (logA : B →* Multiplicative A)
  (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))
  (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)

local notation "P" => normalizedPrincipalSeries I B K m logA
  (Representation.trivial ℂ M ℂ) roots ν
local notation "ρ₀" => (1 / 2 : ℝ) •
  (LinearMap.comp (Algebra.linearMap ℝ ℂ) (∑ α ∈ roots, α))

include hB hlog

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The actual original normalized inducing differential at an arbitrary
original group point is the original parameter plus half-sum applied to
the original logarithm differential, times the original function value.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_normalizedInducing_left_differential
    (f : (P).toSubmodule) (Y : GroupLieAlgebra IB B) (g : G) :
    mfderiv I 𝓘(ℝ, ℂ) (fun h : G ↦ f.val.val (h * g)) (1 : G)
        (mfderiv IB I B.subtype (1 : B) Y) =
      (ν + ρ₀) (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y) *
        f.val.val g := by
  let L : B → A := fun b ↦ (logA b).toAdd
  have hL₀ : L (1 : B) = 0 := by simp [L]
  have hconst : MDifferentiableAt IB 𝓘(ℝ, ℂ)
      (fun _ : B ↦ f.val.val g) (1 : B) := mdifferentiableAt_const
  have hd := normalized_exponential_mfderiv_affine IB (ν + ρ₀)
    (0 : A →ₗ[ℝ] ℂ) L (fun _ : B ↦ f.val.val g) (1 : B)
      (hlog.mdifferentiableAt (by simp)) hconst hL₀ Y (0 : ℂ)
  simp only [zero_smul, add_zero, map_zero, zero_mul, zero_add,
    mvfderiv_const, ContinuousLinearMap.zero_apply] at hd
  have hcov : (fun b : B ↦ f.val.val ((b : G) * g)) =
      fun b : B ↦ Complex.exp ((ν + ρ₀) (L b)) * f.val.val g := by
    funext b
    exact f.val.property b g
  have hleft : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun h : G ↦ f.val.val (h * g)) :=
    f.property.1.comp contMDiff_mul_right
  have hchain := mfderiv_comp_apply_of_eq (1 : B)
    (hleft.mdifferentiableAt (x := (1 : G)) (by simp))
    (hB.mdifferentiableAt (x := (1 : B)) (by simp))
    (show B.subtype (1 : B) = (1 : G) from map_one B.subtype) Y
  calc
    _ = mfderiv IB 𝓘(ℝ, ℂ) (fun b : B ↦ f.val.val ((b : G) * g)) 1 Y :=
      hchain.symm
    _ = _ := by rw [hcov]; exact hd

set_option backward.isDefEq.respectTransparency false in
/-- At the original identity, the actual original principal-series Lie
action of a Borel tangent image is the same original inducing scalar.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_normalizedPrincipalSeries_borel_identity_value
    (f : (P).toSubmodule) (Y : GroupLieAlgebra IB B) :
    (normalizedPrincipalSeriesLieAction I B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
        (1 ⊗ₜ[ℝ] mfderiv IB I B.subtype (1 : B) Y) f).val.val (1 : G) =
      (ν + ρ₀) (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y) *
        f.val.val (1 : G) := by
  let f' : (smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype
      (normalizedInducingRepresentation m logA (Representation.trivial ℂ M ℂ)
        roots ν)).toSubmodule := f
  have heval := differentiatedInducedAction_tmul_apply (I := I) K.subtype B.subtype
    (normalizedInducingRepresentation m logA (Representation.trivial ℂ M ℂ) roots ν)
      (1 : ℂ) (mfderiv IB I B.subtype (1 : B) Y) f' (1 : G)
  change (normalizedPrincipalSeriesLieAction I B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
        (1 ⊗ₜ[ℝ] mfderiv IB I B.subtype (1 : B) Y) f).val.val (1 : G) =
      (1 : ℂ) • rightTranslationDerivative I
        (mfderiv IB I B.subtype (1 : B) Y) f.val.val (1 : G) at heval
  rw [one_smul] at heval
  refine heval.trans ?_
  change mfderiv I 𝓘(ℝ, ℂ) (fun t : G ↦ f.val.val ((1 : G) * t)) 1
    (mfderiv IB I B.subtype 1 Y) = _
  have h := original_normalizedInducing_left_differential I B K IB hB m logA hlog roots ν f Y 1
  have hfun : (fun h : G ↦ f.val.val (h * (1 : G))) =
      (fun t : G ↦ f.val.val ((1 : G) * t)) := by
    funext t
    rw [mul_one, one_mul]
  rw [hfun] at h
  exact h

end OriginalInducing

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootRotations
import LieGroups.HomomorphismDifferential

/-! # Differentiation of projected compact rotations -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {E X K F Y L : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  {I : ModelWithCorners ℝ E X} [Group K] [TopologicalSpace K] [ChartedSpace X K]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y]
  {J : ModelWithCorners ℝ F Y} [Group L] [TopologicalSpace L] [ChartedSpace Y L]

/-- The generator of a projected compact curve is the differential of
the homomorphism applied to its original generator.

Blueprint: unitary_shimura.normalized_root_rotations
-/
theorem rootCompactGenerator_comp_monoidHom
    [LieGroup I ∞ K] [LieGroup J ∞ L]
    (c : K →* L) (hc : ContMDiff I J ∞ c) (γ : ℝ → K)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h₀ : γ 0 = 1) :
    rootCompactGenerator (I := J) (c ∘ γ) (by simp [h₀]) =
      LieGroups.homLieDifferential (I := I) (J := J) c (rootCompactGenerator (I := I) γ h₀) := by
  rw [rootCompactGenerator_eq_mfderiv, rootCompactGenerator_eq_mfderiv]
  let v : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1
  change (mfderiv 𝓘(ℝ, ℝ) J (c ∘ γ) 0) v =
    (mfderiv I J c (1 : K)) ((mfderiv 𝓘(ℝ, ℝ) I γ 0) v)
  rw [mfderiv_comp _ (hc.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp)), h₀]
  rfl

/-- Equality of based curves up to reversal of their parameters gives
equality of their tangent generators up to sign.

Blueprint: unitary_shimura.normalized_root_rotations
-/
theorem rootCompactGenerator_eq_or_neg_of_eq_or_reverse
    (γ β : ℝ → K) (hγ₀ : γ 0 = 1) (hβ₀ : β 0 = 1)
    (hβ : ContMDiff 𝓘(ℝ, ℝ) I ∞ β)
    (h : (∀ t, γ t = β t) ∨ ∀ t, γ t = β (-t)) :
    rootCompactGenerator (I := I) γ hγ₀ = rootCompactGenerator (I := I) β hβ₀ ∨
      rootCompactGenerator (I := I) γ hγ₀ = -rootCompactGenerator (I := I) β hβ₀ := by
  rcases h with h | h
  · left
    simp only [rootCompactGenerator_eq_mfderiv, funext h]
    rfl
  · right
    have hr := rootCompactGenerator_reverse β hβ hβ₀
    simp only [rootCompactGenerator_eq_mfderiv] at hr ⊢
    rw [show γ = fun t ↦ β (-t) from funext h]
    exact hr

end Langlands.RealCoveringGroups

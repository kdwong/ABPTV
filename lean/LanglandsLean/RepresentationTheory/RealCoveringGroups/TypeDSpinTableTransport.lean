import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSpinRightRows
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSpinCoveredNormalizer

/-! # Transport of the tensor and level identities to the original compact types -/

noncomputable section

open CategoryTheory RealCoveringGroup Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

variable {J G E L K : Type*} {N N' W V F X : Type*}
  [Group G] [Group E] [Group L] [Group K] [Group N] [Group N'] [Group W]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F] [AddCommGroup X] [Module ℂ X]

set_option backward.isDefEq.respectTransparency false in
/-- A compact comparison and its normalizer comparison transport the
tensor description of a row, preserving the actual Weyl action. -/
def normalizerTensorEquiv_of_compactComparison
    (D : Subgroup N) [D.Normal] (D' : Subgroup N') [D'.Normal]
    (i : N →* K) (i' : N' →* L) (e : K →* L) (n : N →* N')
    (hi : e.comp i = i'.comp n)
    (w : N ⧸ D →* W) (w' : N' ⧸ D' →* W)
    (hw : ∀ g : N, w (QuotientGroup.mk g) = w' (QuotientGroup.mk (n g)))
    (μ₀ : Representation ℂ L F) (μ : Representation ℂ L V) (σ : Representation ℂ W X)
    (T : Representation.Equiv (normalizerTensorRepresentation D' (μ₀.comp i') (σ.comp w')) (μ.comp i')) :
    Representation.Equiv (normalizerTensorRepresentation D ((μ₀.comp e).comp i) (σ.comp w))
      ((μ.comp e).comp i) := by
  refine Representation.Equiv.mk T.toLinearEquiv fun g ↦ ?_
  have h := T.isIntertwining' (n g)
  have he : e (i g) = i' (n g) := DFunLike.congr_fun hi g
  have hwg : w (QuotientGroup.mk' D g) = w' (QuotientGroup.mk' D' (n g)) := hw g
  simpa only [normalizerTensorRepresentation, Representation.tprod_apply,
    MonoidHom.comp_apply, he, hwg] using h

section Rotation

variable {A H A' H' : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace H]
  [NormedAddCommGroup A'] [NormedSpace ℝ A'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ A H} {I' : ModelWithCorners ℝ A' H'}
  [TopologicalSpace K] [ChartedSpace H K] [TopologicalSpace L] [ChartedSpace H' L]
  [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- A compact isomorphism transports a level bound when each prescribed
curve corresponds to one of the comparison curves. -/
theorem hasRepresentationLevelAtMost_of_compactComparison
    {ι κ : Type*} (e : K →* L) (he : ContMDiff I I' ∞ e)
    (γ : ι → ℝ → K) (γ' : κ → ℝ → L)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (hs' : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I' ∞ (γ' i))
    (h₀ : ∀ i, γ i 0 = 1) (h₀' : ∀ i, γ' i 0 = 1)
    (hγ : ∀ i, ∃ j, ∀ t, e (γ i t) = γ' j t)
    (hV : Module.Finite ℂ V) (μ : Representation ℂ L V)
    (hμ : IsSmoothFiniteRepresentation (I := I') hV μ) (c : ℝ)
    (h : HasRepresentationLevelAtMost (I := I') hV μ hμ
      (fun i ↦ rootCompactGenerator (I := I') (γ' i) (h₀' i)) c) :
    HasRepresentationLevelAtMost (I := I) hV (μ.comp e) (hμ.comp e he)
      (fun i ↦ rootCompactGenerator (I := I) (γ i) (h₀ i)) c := by
  choose f hf using hγ
  exact hasRepresentationLevelAtMost_comp_of_restricted_rotations (I := I') (I' := I) hV μ hμ e he
    f γ' γ hs' hs h₀' h₀ hf c h

end Rotation

end Langlands.RealCoveringGroups

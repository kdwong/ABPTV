import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedInduction
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! # Differentiated right translation of a pointwise tensor -/

noncomputable section

open scoped TensorProduct ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- Right differentiation of a pointwise tensor is the sum of the two
partial right derivatives.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem rightTranslationDerivative_pointwiseTensor
    {E F X Y G H V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [TopologicalSpace Y]
    (I : ModelWithCorners ℝ E X) (J : ModelWithCorners ℝ F Y)
    [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup I ∞ G]
    [Group H] [TopologicalSpace H] [ChartedSpace Y H] [LieGroup J ∞ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    {f : G → V} {h : H → W} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f)
    (hh : ContMDiff J 𝓘(ℝ, W) ∞ h) (Z : E × F) (x : G × H) :
    rightTranslationDerivative (I.prod J) Z (fun u : G × H ↦ f u.1 ⊗ₜ[ℂ] h u.2) x =
      rightTranslationDerivative I Z.1 f x.1 ⊗ₜ[ℂ] h x.2 +
        f x.1 ⊗ₜ[ℂ] rightTranslationDerivative J Z.2 h x.2 := by
  let T := (TensorProduct.mkL ℂ V W).bilinearRestrictScalars ℝ
  let a (g : G) := f (x.1 * g)
  let b (k : H) := h (x.2 * k)
  have ha : ContMDiff I 𝓘(ℝ, V) ∞ a := hf.comp contMDiff_mul_left
  have hb : ContMDiff J 𝓘(ℝ, W) ∞ b := hh.comp contMDiff_mul_left
  have hT : ContDiff ℝ ∞ (fun p : V × W ↦ T p.1 p.2) := T.isBoundedBilinearMap.contDiff
  have hab : ContMDiff (I.prod J) 𝓘(ℝ, V ⊗[ℂ] W) ∞
      (fun p : G × H ↦ T (a p.1) (b p.2)) :=
    hT.contMDiff.comp ((ha.comp contMDiff_fst).prodMk_space (hb.comp contMDiff_snd))
  change mfderiv (I.prod J) 𝓘(ℝ, V ⊗[ℂ] W)
      (fun p : G × H ↦ T (a p.1) (b p.2)) ((1 : G), (1 : H)) Z = _
  rw [mfderiv_prod_eq_add_apply (hab.mdifferentiableAt (by simp))]
  have eq₁ : (fun g : G ↦ T (a g) (b 1)) = T.flip (b 1) ∘ a := rfl
  have eq₂ : (fun k : H ↦ T (a 1) (b k)) = T (a 1) ∘ b := rfl
  rw [eq₁, eq₂, mfderiv_comp 1 (T.flip (b 1)).mdifferentiableAt (ha.mdifferentiableAt (by simp)),
    mfderiv_comp 1 (T (a 1)).mdifferentiableAt (hb.mdifferentiableAt (by simp))]
  have hd₁ : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V ⊗[ℂ] W) (T.flip (b 1)) (a 1) = T.flip (b 1) := by
    let : Module ℝ (V ⊗[ℂ] W) := NormedSpace.complexToReal.toModule
    exact (T.flip (b 1)).hasFDerivAt.hasMFDerivAt.mfderiv
  have hd₂ : mfderiv 𝓘(ℝ, W) 𝓘(ℝ, V ⊗[ℂ] W) (T (a 1)) (b 1) = T (a 1) := by
    let : Module ℝ (V ⊗[ℂ] W) := NormedSpace.complexToReal.toModule
    exact (T (a 1)).hasFDerivAt.hasMFDerivAt.mfderiv
  rw [hd₁, hd₂]
  simp only [ContinuousLinearMap.comp_apply, a, b, mul_one]
  rfl

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.InvariantHermitianForms
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! # Pullback of inner products and tensoring with a nonzero vector -/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

/-- Pull an algebraic inner product back along an injective linear map. -/
@[instance_reducible]
def pullbackInnerProduct {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (c : InnerProductSpace.Core ℂ F) (f : E →ₗ[ℂ] F)
    (hf : Function.Injective f) : InnerProductSpace.Core ℂ E where
  inner x y := c.inner (f x) (f y)
  conj_inner_symm x y := c.conj_inner_symm (f x) (f y)
  re_inner_nonneg x := c.re_inner_nonneg (f x)
  add_left x y z := by rw [map_add, c.add_left]
  smul_left x y r := by rw [map_smul, c.smul_left]
  definite x hx := hf ((c.definite (f x) hx).trans (map_zero f).symm)

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem complex_tmul_left_injective {v : V} (hv : v ≠ 0) :
    Function.Injective (TensorProduct.mk ℂ V W v) := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  let p := (TensorProduct.lid ℂ W).toLinearMap.comp (f.rTensor W)
  have h : Function.LeftInverse p (TensorProduct.mk ℂ V W v) := by
    intro w
    change p (v ⊗ₜ[ℂ] w) = w
    simp [p, hf]
  exact h.injective

end Langlands.RealCoveringGroups

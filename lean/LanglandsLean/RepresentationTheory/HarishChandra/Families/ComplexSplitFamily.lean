import LanglandsLean.RepresentationTheory.HarishChandra.Families.SplitFamily
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Complexifying central split directions -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K C g m : Type*} [Group K] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m}
  {e : PairEmbedding M P}

open TensorProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- Complex linear extension to the complexified space of split parameters.

Blueprint: harish_chandra.split_extension_map
-/
def splitExtension (a : U →ₗ[ℝ] m) : (ℂ ⊗[ℝ] U) →ₗ[ℂ] m :=
  AlgebraTensorModule.lift (LinearMap.toSpanSingleton ℂ _ a)

/-- The value on a simple tensor.

Blueprint: harish_chandra.complex_split_family
-/
theorem splitExtension_tmul (a : U →ₗ[ℝ] m) (z : ℂ) (y : U) :
    splitExtension a (z ⊗ₜ[ℝ] y) = z • a y := by
  rw [splitExtension,AlgebraTensorModule.lift_tmul]
  rfl

set_option maxHeartbeats 920000 in
/-- The three conditions are preserved under complexification.

Blueprint: harish_chandra.complex_split_family
-/
theorem splitExtension_family (a : U →ₗ[ℝ] m)
    (hc : ∀ y (X : m), ⁅a y,X⁆ = 0) (hf : ∀ y k, M.adjoint k (a y) = a y)
    (hk : ∀ y Z, killingForm ℂ g (e.b (a y)) (P.embedding Z) = 0) :
    IsSplitFamily e (splitExtension a) := by
  refine ⟨fun t X ↦ ?_,fun t k ↦ ?_,fun t Z ↦ ?_⟩
  · induction t using TensorProduct.induction_on with
    | zero => rw [map_zero,zero_lie]
    | tmul z y => rw [splitExtension_tmul,smul_lie,hc,smul_zero]
    | add x y hx hy => rw [map_add,add_lie,hx,hy,zero_add]
  · induction t using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]
    | tmul z y => rw [splitExtension_tmul,map_smul,hf]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero,LinearMap.zero_apply]
  | tmul z y => rw [splitExtension_tmul,map_smul,map_smul,LinearMap.smul_apply,hk,smul_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,LinearMap.add_apply,hx,hy,zero_add]

/-- The central family on the complexified split parameter space.

Blueprint: harish_chandra.complex_split_family
-/
theorem exists_complex_split_family (a : U →ₗ[ℝ] m)
    (hc : ∀ y (X : m), ⁅a y,X⁆ = 0) (hf : ∀ y k, M.adjoint k (a y) = a y)
    (hk : ∀ y Z, killingForm ℂ g (e.b (a y)) (P.embedding Z) = 0) :
    ∃ A : (ℂ ⊗[ℝ] U) →ₗ[ℂ] m, (∀ (z : ℂ) y, A (z ⊗ₜ[ℝ] y) = z • a y) ∧ IsSplitFamily e A :=
  ⟨splitExtension a,splitExtension_tmul a,splitExtension_family a hc hf hk⟩

end Langlands.HarishChandra.Parabolic

import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraModules
import LanglandsLean.AlgebraicGroups.ReductiveGroups.RationalSubgroupClosure

/-! # Multiplication of algebraic points and convolution -/

noncomputable section

open Langlands.RealCoveringGroups WithConv
open scoped TensorProduct

namespace Langlands.HarishChandra

variable {A B : Type*} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]

theorem convPoint_apply (x y : WithConv (A →ₐ[ℂ] ℂ)) (a : A) :
    (x * y).ofConv a = x.ofConv (TensorProduct.rid ℂ A
      (y.ofConv.toLinearMap.lTensor A (Coalgebra.comul a))) := by
  rw [AlgHom.convMul_apply]
  generalize Coalgebra.comul (R := ℂ) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add _ _ h₁ h₂ => rw [map_add,map_add,map_add,map_add,h₁,h₂]

/-- Evaluation identifies the group with the convolution group of points.

Blueprint: harish_chandra.convolution_points
-/
def convolutionPoints {K : Type*} [Group K] (G : ComplexAffineGroup K) :
    K ≃* WithConv (G.Coord →ₐ[ℂ] ℂ) where
  toEquiv := G.point.trans (WithConv.equiv _).symm
  map_mul' k l := by
    apply WithConv.ofConv_injective
    refine AlgHom.ext fun a ↦ ?_
    exact (G.point_mul k l a).trans (convPoint_apply (toConv (G.point k)) (toConv (G.point l)) a).symm

/-- Restriction of points along a Hopf algebra map.

Blueprint: harish_chandra.convolution_points
-/
def pullPoints (q : A →ₐc[ℂ] B) :
    WithConv (B →ₐ[ℂ] ℂ) →* WithConv (A →ₐ[ℂ] ℂ) where
  toFun p := toConv (p.ofConv.comp q.toAlgHom)
  map_one' := by
    apply WithConv.ofConv_injective
    refine AlgHom.ext fun a ↦ ?_
    change (1 : WithConv (B →ₐ[ℂ] ℂ)).ofConv (q a) = _
    rw [AlgHom.convOne_apply,AlgHom.convOne_apply,CoalgHomClass.counit_comp_apply]
  map_mul' x y := by
    apply WithConv.ofConv_injective
    refine AlgHom.ext fun a ↦ ?_
    change (x*y).ofConv (q a) =
      (toConv (x.ofConv.comp q.toAlgHom) * toConv (y.ofConv.comp q.toAlgHom)).ofConv a
    rw [AlgHom.convMul_apply,AlgHom.convMul_apply,← CoalgHomClass.map_comp_comul_apply]
    generalize Coalgebra.comul (R := ℂ) a = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rw [TensorProduct.map_tmul,Algebra.TensorProduct.lift_tmul,
        Algebra.TensorProduct.lift_tmul]; rfl
    | add _ _ h₁ h₂ => rw [map_add,map_add,map_add,h₁,h₂]

end Langlands.HarishChandra

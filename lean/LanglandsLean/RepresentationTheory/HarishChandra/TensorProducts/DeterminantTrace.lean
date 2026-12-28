import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.PairTensorPower
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # The infinitesimal determinant on a quotient -/

noncomputable section

open Module Langlands.RealCoveringGroups
open scoped TensorProduct

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {n : ℕ}


open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The cofactor identity for the first variation, including singular matrices.

Blueprint: harish_chandra.determinant_trace
-/
theorem determinant_change (M C : Matrix I I ℂ) (D : I → I → ℂ)
    (h : ∀ i j, D i j = (C * Mᵀ) j i) :
    ∑ i, (M.updateRow i (D i)).det = (∑ i, C i i) • M.det := by
  calc
    _ = (Mᵀ.adjugate * (C * Mᵀ)).trace := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Matrix.cramer_transpose_apply,Matrix.cramer_eq_adjugate_mulVec,
        Matrix.mulVec,dotProduct,Matrix.diag_apply,Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (h i j)
    _ = _ := by
      rw [Matrix.trace_mul_comm,Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.det_transpose,
        Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,smul_eq_mul,mul_comm]
      rfl

/-- A change of each input by an endomorphism acting on the quotient by C.

Blueprint: harish_chandra.determinant_trace
-/
theorem determinant_trace (p : V →ₗ[ℂ] I → ℂ) (A : End ℂ V) (C : Matrix I I ℂ)
    (h : ∀ v i, p (A v) i = ∑ j, C i j * p v j) (v : I → V) :
    ∑ i, (detRowAlternating.compLinearMap p) (Function.update v i (A (v i))) =
      (∑ i, C i i) • (detRowAlternating.compLinearMap p) v := by
  let M : Matrix I I ℂ := Matrix.of (p ∘ v)
  have hd (i j) : p (A (v i)) j = (C * Mᵀ) j i := h _ _
  refine Eq.trans ?_ (determinant_change M C (fun i ↦ p (A (v i))) hd)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change detRowAlternating (p ∘ Function.update v i (A (v i))) = _
  rw [Function.comp_update]
  rfl

/-- The weight of the determinant functional on the tensor power.

Blueprint: harish_chandra.determinant_trace
-/
theorem PairTensorPower.determinant_weight (T : PairTensorPower P ρ σ n)
    (p : V →ₗ[ℂ] Fin n → ℂ) (X : g) (C : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ v i, p (σ X v) i = ∑ j, C i j * p v j) :
    let l := T.linearForms.symm (detRowAlternating.compLinearMap p).toMultilinearMap
    ∀ w, l (T.differential X w) = (∑ i, C i i) • l w := by
  let l := T.linearForms.symm (detRowAlternating.compLinearMap p).toMultilinearMap
  have he : l.comp (T.differential X) = (∑ i, C i i) • l := by
    apply T.ext
    intro f
    rw [LinearMap.comp_apply,T.diagonalLie,map_sum,LinearMap.smul_apply]
    simp only [l,T.form]
    exact determinant_trace p _ C h f
  exact fun w ↦ LinearMap.congr_fun he w

end Langlands.HarishChandra

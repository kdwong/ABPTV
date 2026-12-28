import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.PairTensorPower
import Mathlib.LinearAlgebra.Alternating.Basic

/-! # Alternation of the diagonal infinitesimal action -/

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


variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  {I : Type*} [Fintype I] [DecidableEq I]

/-- Alternation commutes with diagonal differentiation.

Blueprint: harish_chandra.alternating_trace
-/
theorem alternating_diagonal (F : MultilinearMap ℂ (fun _ : I ↦ V) W)
    (A : End ℂ V) (B : End ℂ W)
    (h : ∀ v, B (F v) = ∑ i, F (Function.update v i (A (v i)))) (v : I → V) :
    B (F.alternatization v) = ∑ i, F.alternatization (Function.update v i (A (v i))) := by
  simp only [MultilinearMap.alternatization_apply,MultilinearMap.domDomCongr_apply,
    Units.smul_def,map_sum,map_zsmul,h,Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (γ := I)]
  refine Finset.sum_congr rfl fun π _ ↦ Fintype.sum_equiv π _ _ fun i ↦ ?_
  have he := Function.update_comp_eq_of_injective v π.injective i (A (v (π i)))
  exact congrArg (fun w ↦ (Equiv.Perm.sign π : ℤ) • F w) he.symm

/-- On the alternating tensor of a tuple the scalar is the sum of the diagonal entries.

Blueprint: harish_chandra.alternating_trace
-/
theorem alternating_trace (F : V [⋀^I]→ₗ[ℂ] W) (v : I → V)
    (A : End ℂ V) (c : I → I → ℂ) (h : ∀ i, A (v i) = ∑ j, c i j • v j) :
    ∑ i, F (Function.update v i (A (v i))) = (∑ i, c i i) • F v := by
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let L := F.toMultilinearMap.toLinearMap v i
  change L (A (v i)) = _
  rw [h,map_sum,Finset.sum_eq_single i]
  · rw [map_smul]
    change c i i • F (Function.update v i (v i)) = _
    rw [Function.update_eq_self]
  · intro j _ hji
    rw [map_smul]
    have hz : L (v j) = 0 := F.map_eq_zero_of_eq (Function.update v i (v j))
      (i := j) (j := i) (by rw [Function.update_self,Function.update_of_ne hji]) hji
    rw [hz,smul_zero]
  · simp

/-- The determinant weight of the subspace in tensor notation.

Blueprint: harish_chandra.alternating_trace
-/
theorem PairTensorPower.alternating_weight (T : PairTensorPower P ρ σ n)
    (X : g) (v : Fin n → V) (c : Fin n → Fin n → ℂ)
    (h : ∀ i, σ X (v i) = ∑ j, c i j • v j) :
    T.differential X (T.pure.alternatization v) =
      (∑ i, c i i) • T.pure.alternatization v := by
  rw [alternating_diagonal T.pure (σ X) (T.differential X) (T.diagonalLie X)]
  exact alternating_trace _ _ _ _ h

end Langlands.HarishChandra

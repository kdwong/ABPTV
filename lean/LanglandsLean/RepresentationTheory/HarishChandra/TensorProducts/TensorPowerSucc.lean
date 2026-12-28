import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.PairTensorPower

/-! # A further diagonal tensor factor -/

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


namespace PairTensorPower

variable (T : PairTensorPower P ρ σ n)

/-- Adjoin the first tensor factor.

Blueprint: harish_chandra.tensor_power_succ
-/
def cons : MultilinearMap ℂ (fun _ : Fin (n+1) ↦ V) (V ⊗[ℂ] T.W) :=
  LinearMap.uncurryLeft (M := fun _ : Fin (n+1) ↦ V)
    { toFun := fun v ↦ (TensorProduct.mk ℂ V T.W v).compMultilinearMap T.pure
      map_add' := fun x y ↦ MultilinearMap.ext fun f ↦ TensorProduct.add_tmul x y (T.pure f)
      map_smul' := fun a x ↦ MultilinearMap.ext fun f ↦ TensorProduct.smul_tmul' a x (T.pure f) }

/-- The formula on tuples.

Blueprint: harish_chandra.tensor_power_succ
-/
theorem cons_apply (f : Fin (n+1) → V) :
    T.cons f = f 0 ⊗ₜ[ℂ] T.pure (Fin.tail f) := rfl

set_option maxHeartbeats 1000000 in
/-- The universal property is preserved on adjoining one factor.

Blueprint: harish_chandra.tensor_power_succ
-/
theorem cons_universal :
    Function.Bijective (fun l : Dual ℂ (V ⊗[ℂ] T.W) ↦ l.compMultilinearMap T.cons) := by
  constructor
  · intro l q heq
    refine TensorProduct.ext' fun v w ↦ ?_
    have e : l.comp (TensorProduct.mk ℂ V T.W v) = q.comp (TensorProduct.mk ℂ V T.W v) := by
      apply T.ext
      intro f
      have hh : l (T.cons (Fin.cons v f)) = q (T.cons (Fin.cons v f)) :=
        DFunLike.congr_fun heq (show Fin (n+1) → V from Fin.cons v f)
      rw [T.cons_apply,Fin.cons_zero,Fin.tail_cons] at hh
      exact hh
    exact LinearMap.congr_fun e w
  · intro l
    refine ⟨TensorProduct.lift (T.linearForms.symm.toLinearMap.comp l.curryLeft),
      MultilinearMap.ext fun f ↦ ?_⟩
    change TensorProduct.lift (T.linearForms.symm.toLinearMap.comp l.curryLeft) (T.cons f) = _
    rw [T.cons_apply,TensorProduct.lift.tmul,LinearMap.comp_apply,LinearEquiv.coe_coe,T.form,
      MultilinearMap.curryLeft_apply,Fin.cons_self_tail]

/-- Differentiate first in the new factor and then in each old factor.

Blueprint: harish_chandra.tensor_power_succ
-/
theorem cons_differential (X : g) (f : Fin (n+1) → V) :
    diagonal σ T.differential X (T.cons f) =
      ∑ i, T.cons (Function.update f i (σ X (f i))) := by
  rw [Fin.sum_univ_succ,T.cons_apply,T.cons_apply,Function.update_self,
    Fin.tail_update_zero,diagonal_tmul,T.diagonalLie,TensorProduct.tmul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [T.cons_apply,Fin.tail_update_succ,Function.update_of_ne (Fin.succ_ne_zero i).symm]
  rfl

/-- The diagonal tensor power in the next degree.

Blueprint: harish_chandra.tensor_power_succ
-/
def succ [Module.Finite ℂ V] (h : IsGKModule P ρ σ) : PairTensorPower P ρ σ (n+1) where
  W := V ⊗[ℂ] T.W
  compact := ρ.tprod T.compact
  differential := diagonal σ T.differential
  compatible := tensor h T.compatible
  pure := T.cons
  diagonalK k f := by
    rw [T.cons_apply,T.cons_apply,Representation.tprod_apply,TensorProduct.map_tmul,T.diagonalK]
    rfl
  diagonalLie := T.cons_differential
  universal := T.cons_universal

end PairTensorPower

end Langlands.HarishChandra

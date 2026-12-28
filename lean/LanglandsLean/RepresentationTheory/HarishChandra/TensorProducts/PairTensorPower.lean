import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.Tensor
import Mathlib.LinearAlgebra.Multilinear.Curry

/-! # Diagonal tensor powers and scalar multilinear forms -/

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


/-- A finite-dimensional tensor power with the diagonal actions.

Blueprint: harish_chandra.pair_tensor_power
-/
structure PairTensorPower (P : HarishChandraPair K g) (ρ : Representation ℂ K V)
    (σ : g →ₗ⁅ℂ⁆ End ℂ V) (n : ℕ) where
  W : Type v
  [add : AddCommGroup W]
  [mod : Module ℂ W]
  [finite : Module.Finite ℂ W]
  compact : Representation ℂ K W
  differential : g →ₗ⁅ℂ⁆ End ℂ W
  compatible : IsGKModule P compact differential
  pure : MultilinearMap ℂ (fun _ : Fin n ↦ V) W
  diagonalK : ∀ k f, compact k (pure f) = pure (fun i ↦ ρ k (f i))
  diagonalLie : ∀ X f, differential X (pure f) =
    ∑ i, pure (Function.update f i (σ X (f i)))
  universal : Function.Bijective (fun l : Dual ℂ W ↦ l.compMultilinearMap pure)

attribute [instance] PairTensorPower.add PairTensorPower.mod PairTensorPower.finite

namespace PairTensorPower

variable (T : PairTensorPower P ρ σ n)

/-- Restriction to pure tensors.

Blueprint: harish_chandra.pair_tensor_power
-/
def linearForms :
    Dual ℂ T.W ≃ₗ[ℂ] MultilinearMap ℂ (fun _ : Fin n ↦ V) ℂ :=
  LinearEquiv.ofBijective
    { toFun := fun l ↦ l.compMultilinearMap T.pure
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } T.universal

/-- Evaluation of the restriction is evaluation on the pure tensor.

Blueprint: harish_chandra.pair_tensor_power
-/
theorem linearForms_apply (l : Dual ℂ T.W) (f : Fin n → V) :
    T.linearForms l f = l (T.pure f) := rfl

/-- A form on the tensor power is determined by its values on the pure tensors.

Blueprint: harish_chandra.pair_tensor_power
-/
theorem ext {l q : Dual ℂ T.W} (h : ∀ f, l (T.pure f) = q (T.pure f)) : l = q :=
  T.linearForms.injective (MultilinearMap.ext h)

/-- Extension of scalar multilinear forms.

Blueprint: harish_chandra.pair_tensor_power
-/
theorem form (q : MultilinearMap ℂ (fun _ : Fin n ↦ V) ℂ) (f : Fin n → V) :
    T.linearForms.symm q (T.pure f) = q f :=
  DFunLike.congr_fun (T.linearForms.apply_symm_apply q) f

end PairTensorPower

end Langlands.HarishChandra

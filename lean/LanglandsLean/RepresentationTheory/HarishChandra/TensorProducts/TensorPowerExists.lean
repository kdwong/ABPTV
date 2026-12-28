import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.TensorPowerZero
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.TensorPowerSucc

/-! # Existence of all finite diagonal tensor powers -/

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


/-- Diagonal tensor powers in arbitrary degree.

Blueprint: harish_chandra.tensor_power_exists
-/
theorem pair_tensor_power [Module.Finite ℂ V] (h : IsGKModule P ρ σ) (m : ℕ) :
    Nonempty (PairTensorPower P ρ σ m) := by
  induction m with
  | zero => exact ⟨PairTensorPower.zero P ρ σ⟩
  | succ m ih =>
    obtain ⟨T⟩ := ih
    exact ⟨T.succ h⟩

end Langlands.HarishChandra

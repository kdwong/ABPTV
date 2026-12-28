import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedTransport
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPower
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Hom

/-! # The exponent condition in the opposite orientation -/

noncomputable section

open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups

open HarishChandra HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι X Y E : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup E] [Module ℂ E]
  {P : RootPairing ι ℝ X Y} {J : Set ι} [Fintype J] {ρM : X}
  {H l : Type*} [Group H] [LieRing l] [LieAlgebra ℂ l]
  {Q : HarishChandraPair H l} {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  {Z : Dual ℝ X → l} {N : Set l}

set_option maxHeartbeats 1300000 in
/-- Changing the positive system in the Levi by compact conjugation preserves the test.

Blueprint: unitary_shimura.opposite_tempered
-/
theorem HasTemperedExponents.opposite {Z' : Dual ℝ X → l} {M : Set l}
    (ht : HasTemperedExponents P J ρM (fun y ↦ d (Z y)) (d '' N))
    (h : IsGKModule Q τ d) (k : H) (D : Dual ℝ X → Dual ℝ X) (hD : Function.Surjective D)
    (π : _root_.Equiv.Perm J) (hr : ∀ y, D y ρM = y ρM)
    (hπ : ∀ y (i : J), D y (P.root (π i)) = y (P.root i))
    (hH : ∀ y, Q.adjoint k (Z y) = Z' (D y))
    (hN : ∀ A ∈ N, Q.adjoint k A ∈ Submodule.span ℂ M) :
    HasTemperedExponents P J ρM (fun y ↦ d (Z' y)) (d '' M) := by
  have hs : Function.Surjective (τ k) := by
    refine fun v ↦ ⟨τ k⁻¹ v,?_⟩
    rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
  refine ht.transport (RingEquiv.refl ℂ) (fun _ ↦ rfl) (τ k) hs D hD π hr hπ ?_ ?_
  · intro y v
    change τ k (d (Z y) v) = d (Z' (D y)) (τ k v)
    rw [h.2.1,hH]
  rintro _ ⟨A,hA,rfl⟩ v
  change τ k (d A v) ∈ power (d '' M) 1
  rw [h.2.1]
  have hu := hN A hA
  generalize Q.adjoint k A = W at hu ⊢
  induction hu using Submodule.span_induction with
  | mem X hx =>
    exact apply_mem (N := d '' M) (Y := d X) ⟨X,hx,rfl⟩ (n := 0) (v := τ k v) Submodule.mem_top
  | zero => rw [map_zero,LinearMap.zero_apply];exact Submodule.zero_mem _
  | add X Y _ _ hx hy => rw [map_add,LinearMap.add_apply];exact Submodule.add_mem _ hx hy
  | smul c X _ hx => rw [map_smul,LinearMap.smul_apply];exact Submodule.smul_mem _ c hx

end Langlands.RealCoveringGroups

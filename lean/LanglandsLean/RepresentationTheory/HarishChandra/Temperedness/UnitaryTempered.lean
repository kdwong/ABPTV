import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.HermitianTempered
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealDirectionsSpan
import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.OppositeTempered
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianHarishChandraModules

/-! # The two signs of the exponent test from a single unitary module -/

noncomputable section

open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups

open HarishChandra HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι X Y E : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup E] [Module ℂ E]
  {P : RootPairing ι ℝ X Y} {J : Set ι} [Fintype J] {ρM : X}
  [Module ℝ E] [IsScalarTower ℝ ℂ E]
  {C H l₀ : Type*} [Group C] [Group H] [LieRing l₀] [LieAlgebra ℝ l₀]

open scoped TensorProduct

variable {Q : HarishChandraPair H (ℂ ⊗[ℝ] l₀)} {τ : Representation ℂ H E}
  {d : (ℂ ⊗[ℝ] l₀) →ₗ⁅ℂ⁆ End ℂ E} {r : C →* H}
  {Z Z' : Dual ℝ X → (ℂ ⊗[ℝ] l₀)} {N M : Set (ℂ ⊗[ℝ] l₀)}

set_option maxHeartbeats 1800000 in
/-- It suffices to impose the ordinary exponent criterion for the original Levi module
in one orientation.

Blueprint: unitary_shimura.unitary_tempered
-/
theorem HasTemperedExponents.unitary_pair [(joint τ d).IsIrreducible]
    (ht : HasTemperedExponents P J ρM (fun y ↦ d (Z y)) (d '' N))
    (h : IsUnitarizableHarishChandraModule Q r τ d)
    (hd : ∀ f : Q.group.Coord, (∀ k, Q.group.point (r k) f = 0) → f = 0)
    (hZ : ∀ y, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = Z y)
    (hN : ∀ Y ∈ N, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = Y)
    (k : H) (D : Dual ℝ X → Dual ℝ X) (hD : Function.Surjective D)
    (π : _root_.Equiv.Perm J) (hr : ∀ y, D y ρM = y ρM)
    (hπ : ∀ y (i : J), D y (P.root (π i)) = y (P.root i))
    (hH : ∀ y, Q.adjoint k (Z y) = Z' (D y))
    (hM : ∀ A ∈ N, Q.adjoint k A ∈ Submodule.span ℂ M) :
    HasTemperedExponents P J ρM (fun y ↦ dualLie h.1.1 (Z y)) (dualLie h.1.1 '' N) ∧
    HasTemperedExponents P J ρM (fun y ↦ d (Z' y)) (d '' M) := by
  refine ⟨?_,ht.opposite h.1.1 k D hD π hr hπ hH hM⟩
  obtain ⟨B,hB,hp⟩ := (isUnitarizableHarishChandraModule_iff Q r τ d).mp h
  have : Nontrivial E := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (FreeMonoid (H ⊕ (ℂ ⊗[ℝ] l₀)))) (joint τ d).asModule
  obtain ⟨v,hv⟩ := exists_ne (0 : E)
  have hn : B v v ≠ 0 := fun he ↦ (hp v hv).ne' (by rw [he,Complex.zero_re])
  have hu := real_directions_span l₀
  refine ht.contragredient h.1.1 h.1.2.1 hd B hB.2.1.2.1 ⟨v,v,hn⟩ hu ?_ hZ (fun _ ↦ hN _)
  rintro _ ⟨A,rfl⟩
  exact hB.2.1.2.2 A

end Langlands.RealCoveringGroups

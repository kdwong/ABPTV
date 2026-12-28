import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedTransport
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianDual

/-! # Temperedness of the contragredient from a Hermitian form -/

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

set_option maxHeartbeats 1200000 in
/-- Real split and root directions give the same real parts after contragredience.

Blueprint: unitary_shimura.hermitian_tempered
-/
theorem HasTemperedExponents.contragredient [(joint τ d).IsIrreducible] {C : Type*}
    [Group C] {r : C →* H} (ht : HasTemperedExponents P J ρM (fun y ↦ d (Z y)) (d '' N))
    (h : IsGKModule Q τ d) (ha : Q.group.FiniteMultiplicities τ)
    (hd : ∀ f : Q.group.Coord, (∀ k, Q.group.point (r k) f = 0) → f = 0)
    (B : E →ₗ⋆[ℂ] Dual ℂ E) (hk : ∀ k v w, B (τ (r k) v) (τ (r k) w) = B v w)
    (hb : ∃ v w, B v w ≠ 0) {U : Set l} (hu : Submodule.span ℂ U = ⊤)
    (hs : ∀ X ∈ U, ∀ v w, B (d X v) w + B v (d X w) = 0)
    (hZ : ∀ y, Z y ∈ U) (hN : N ⊆ U) :
    HasTemperedExponents P J ρM (fun y ↦ dualLie h (Z y)) (dualLie h '' N) := by
  obtain ⟨T,hT,_,he⟩ := contragredient_of_sesquilinear h ha hd B hk hb hu hs
  refine ht.transport starRingAut (fun _ ↦ rfl) T hT id Function.surjective_id
    (_root_.Equiv.refl _) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun y ↦ he _ (hZ y)) ?_
  rintro _ ⟨A,hA,rfl⟩ v
  change T (d A v) ∈ power (dualLie h '' N) 1
  rw [he _ (hN hA)]
  exact apply_mem (N := dualLie h '' N) (Y := dualLie h A) ⟨A,hA,rfl⟩ (n := 0) (v := T v) Submodule.mem_top

end Langlands.RealCoveringGroups

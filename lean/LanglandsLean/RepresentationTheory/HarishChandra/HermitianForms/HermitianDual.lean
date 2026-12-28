import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianFiniteDual
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSimplicity

/-! # The conjugate-linear identification with the admissible contragredient -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra

variable {C K V : Type*} [Group C] [Group K] [AddCommGroup V] [Module ℂ V]
   {ρ : Representation ℂ K V}
  {r : C →* K}

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {d : g →ₗ⁅ℂ⁆ End ℂ V}

set_option maxHeartbeats 1450000 in
/-- A nonzero form invariant under a compact real form and a spanning set of
real infinitesimal actions maps onto the restricted dual of a simple module.

Blueprint: harish_chandra.hermitian_dual
-/
theorem contragredient_of_sesquilinear [(joint ρ d).IsIrreducible]
    (h : IsGKModule P ρ d) (ha : P.group.FiniteMultiplicities ρ)
    (hd : ∀ f : P.group.Coord, (∀ k, P.group.point (r k) f = 0) → f = 0)
    (B : V →ₗ⋆[ℂ] Dual ℂ V) (hk : ∀ k v w, B (ρ (r k) v) (ρ (r k) w) = B v w)
    (hb : ∃ v w, B v w ≠ 0) {U : Set g} (hu : Submodule.span ℂ U = ⊤)
    (hs : ∀ X ∈ U, ∀ v w, B (d X v) w + B v (d X w) = 0) :
    ∃ T : V →ₗ⋆[ℂ] (finitePart ρ.dual).toSubmodule, Function.Surjective T ∧
      (∀ v, (T v).val = B v) ∧ ∀ X ∈ U, ∀ v, T (d X v) = dualLie h X (T v) := by
  obtain ⟨T,hT,hK⟩ := sesquilinear_image h.1 hd B hk
  have hsk (X) (hx : X ∈ U) (v) : T (d X v) = dualLie h X (T v) := by
    refine Subtype.ext (LinearMap.ext fun w ↦ ?_)
    change (T (d X v)).val w = -(T v).val (d X w)
    rw [hT,hT]
    exact eq_neg_of_add_eq_zero_left (hs X hx v w)
  have hL (X) : T.range ≤ T.range.comap (dualLie h X) := by
    rintro _ ⟨v,rfl⟩
    change dualLie h X (T v) ∈ T.range
    have hx : X ∈ Submodule.span ℂ U := hu.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem Y hY => exact ⟨d Y v,hsk Y hY v⟩
    | zero => rw [map_zero,LinearMap.zero_apply]; exact T.range.zero_mem
    | add X Y _ _ hX hY => rw [map_add,LinearMap.add_apply];exact T.range.add_mem hX hY
    | smul c X _ hX => rw [map_smul,LinearMap.smul_apply];exact T.range.smul_mem c hX
  have := dual_irreducible h ha
  let W := stable T.range hK hL
  have hw : W ≠ ⊥ := by
    obtain ⟨v,w,hv⟩ := hb
    intro he
    have hz : T v = 0 := show T v ∈ (⊥ : Subrepresentation (joint (dual ρ) (dualLie h))) from
      he ▸ (show T v ∈ W from ⟨v,rfl⟩)
    exact hv (by rw [← hT,hz];rfl)
  have ht : W = ⊤ := (eq_bot_or_eq_top W).resolve_left hw
  exact ⟨T,fun v ↦ (show v ∈ W from ht.symm ▸ Submodule.mem_top),hT,hsk⟩

end Langlands.HarishChandra

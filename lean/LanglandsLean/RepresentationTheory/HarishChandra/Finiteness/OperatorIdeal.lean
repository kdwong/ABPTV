import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.Finiteness.Basic

/-! # Local units on subquotients -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {k V M : Type*} [Field k] [AddCommGroup V] [Module k V] [Monoid M]

/-- A multiplicatively closed operator space stable under the two
actions and preserving the subrepresentation lattice.

Blueprint: harish_chandra.operator_ideal
-/
structure IsOperatorIdeal (π : Representation k M V) (I : Submodule k (End k V)) : Prop where
  left : ∀ m T, T ∈ I → π m * T ∈ I
  right : ∀ m T, T ∈ I → T * π m ∈ I
  mul : ∀ S T, S ∈ I → T ∈ I → S * T ∈ I
  stable : ∀ T ∈ I, ∀ C : Subrepresentation π, ∀ v ∈ C, T v ∈ C

variable {π : Representation k M V} {I : Submodule k (End k V)}

namespace IsOperatorIdeal

private theorem extend (h : IsOperatorIdeal π I) {T S : End k V}
    (ht : T ∈ I) (hs : S ∈ I) (v : V) (he : S (v - T v) = v - T v) :
    T + S - S * T ∈ I ∧ (T + S - S * T) v = v ∧
      ∀ x, T x = x → (T + S - S * T) x = x := by
  refine ⟨I.sub_mem (I.add_mem ht hs) (h.mul _ _ hs ht),?_,fun x hx ↦ ?_⟩
  · rw [LinearMap.sub_apply,LinearMap.add_apply,End.mul_apply,add_sub_assoc,
      ← map_sub,he,add_sub_cancel]
  rw [LinearMap.sub_apply,LinearMap.add_apply,End.mul_apply,hx,add_sub_cancel_right]

set_option maxHeartbeats 740000 in
/-- Local units on a submodule and a single witness on the simple
quotient give a local unit at every vector of the extension.

Blueprint: harish_chandra.operator_ideal
-/
theorem step (h : IsOperatorIdeal π I) {B C : Subrepresentation π}
    (hbc : B < C) (hm : ∀ D, B < D → D ≤ C → D = C)
    (hb : ∀ v ∈ B, ∃ T ∈ I, T v = v)
    {w : V} (hw : w ∈ C) (hn : w ∉ B) (he : ∃ T ∈ I, T w = w) :
    ∀ v ∈ C, ∃ T ∈ I, T v = v := by
  let U : Submodule k V :=
    { carrier := {v | v ∈ C ∧ ∀ T ∈ I, T v ∈ B}
      zero_mem' := ⟨C.toSubmodule.zero_mem,fun T _ ↦ by rw [map_zero]; exact B.toSubmodule.zero_mem⟩
      add_mem' := fun hx hy ↦ ⟨C.toSubmodule.add_mem hx.1 hy.1,fun T ht ↦ by
        rw [map_add]; exact B.toSubmodule.add_mem (hx.2 T ht) (hy.2 T ht)⟩
      smul_mem' := fun c _ hx ↦ ⟨C.toSubmodule.smul_mem c hx.1,fun T ht ↦ by
        rw [map_smul]; exact B.toSubmodule.smul_mem _ (hx.2 T ht)⟩ }
  let D : Subrepresentation π :=
    ⟨U,fun m v hv ↦ ⟨C.apply_mem_toSubmodule m hv.1,fun T ht ↦ hv.2 _ (h.right m T ht)⟩⟩
  have hbD : B ≤ D := fun v hv ↦ ⟨hbc.le hv,fun T ht ↦ h.stable T ht B v hv⟩
  have hD : D = B := by
    rcases hbD.eq_or_lt with hh|hh
    · exact hh.symm
    have hj : w ∈ D := (hm D hh (fun _ hx ↦ hx.1)).symm ▸ hw
    obtain ⟨T,ht,hT⟩ := he
    exact (hn (hT ▸ hj.2 T ht)).elim
  intro v hv
  by_cases hv' : v ∈ B
  · exact hb v hv'
  let L : Submodule k V := I.map (LinearMap.applyₗ v)
  let R : Subrepresentation π :=
    ⟨B.toSubmodule ⊔ L,fun m x hx ↦ by
      obtain ⟨u,hu,y,⟨T,ht,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add]
      exact Submodule.mem_sup.mpr ⟨_,B.apply_mem_toSubmodule m hu,_,⟨_,h.left m T ht,rfl⟩,rfl⟩⟩
  have hbr : B < R := by
    refine ⟨fun _ hx ↦ Submodule.mem_sup_left hx,fun hr ↦ hv' ?_⟩
    rw [← hD]
    exact ⟨hv,fun T ht ↦ hr (Submodule.mem_sup_right ⟨T,ht,rfl⟩)⟩
  have hrc : R ≤ C := by
    change B.toSubmodule ⊔ L ≤ C.toSubmodule
    refine sup_le (show B.toSubmodule ≤ C.toSubmodule from hbc.le) ?_
    rintro _ ⟨T,ht,rfl⟩
    exact h.stable T ht C v hv
  have hvR : v ∈ R := (hm R hbr hrc).symm ▸ hv
  obtain ⟨b,hb',y,⟨T,ht,rfl⟩,hy⟩ := Submodule.mem_sup.mp hvR
  change b + T v = v at hy
  obtain ⟨S,hs,he⟩ := hb b hb'
  have hh := h.extend ht hs v (by rw [← eq_sub_of_add_eq hy]; exact he)
  exact ⟨_,hh.1,hh.2.1⟩

/-- Pointwise local units can be chosen simultaneously on a finite span.

Blueprint: harish_chandra.operator_ideal
-/
theorem common (h : IsOperatorIdeal π I) (hp : ∀ v, ∃ T ∈ I, T v = v)
    (U : Submodule k V) [Module.Finite k U] : ∃ T ∈ I, ∀ v ∈ U, T v = v := by
  classical
  have hex (s : Finset U) : ∃ T ∈ I, ∀ v ∈ s, T v.val = v.val := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,I.zero_mem,fun v hv ↦ (Finset.notMem_empty v hv).elim⟩
    | @insert v s _ ih =>
      obtain ⟨T,ht,hT⟩ := ih
      obtain ⟨S,hs,he⟩ := hp (v.val - T v.val)
      obtain ⟨ht',hv,hv'⟩ := h.extend ht hs v.val he
      refine ⟨_,ht',fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hv
      exact hv' _ (hT _ hx)
  obtain ⟨s,hs⟩ := Module.finite_def.mp (inferInstance : Module.Finite k U)
  obtain ⟨T,ht,hT⟩ := hex s
  refine ⟨T,ht,fun v hv ↦ ?_⟩
  have hw : (⟨v,hv⟩ : U) ∈ Submodule.span k (s : Set U) := hs.symm ▸ Submodule.mem_top
  change T (⟨v,hv⟩ : U).val = (⟨v,hv⟩ : U).val
  generalize (⟨v,hv⟩ : U) = u at hw ⊢
  induction hw using Submodule.span_induction with
  | mem x hx => exact hT _ hx
  | zero => exact map_zero T
  | add x y _ _ hx hy => rw [Submodule.coe_add,map_add,hx,hy]
  | smul c x _ hx => rw [Submodule.coe_smul_of_tower,map_smul,hx]

end IsOperatorIdeal

end Langlands.HarishChandra

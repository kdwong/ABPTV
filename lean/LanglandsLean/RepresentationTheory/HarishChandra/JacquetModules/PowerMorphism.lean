import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPower
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Hom

/-! # Nilradical powers under morphisms -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {τ : Representation ℂ K W} {δ : g →ₗ⁅ℂ⁆ End ℂ W}
  (q : Hom ρ σ τ δ) (R : Set g)

/-- Nilradical powers map into the corresponding powers.

Blueprint: harish_chandra.power_morphism
-/
theorem map_power_le (d : ℕ) :
    power (σ '' R) d ≤ (power (δ '' R) d).comap q.toLinearMap := by
  induction d with
  | zero => exact fun _ _ ↦ Submodule.mem_top
  | succ d ih =>
    apply power_le
    rintro _ ⟨Y,hY,rfl⟩ v hv
    change q (σ Y v) ∈ power (δ '' R) (d+1)
    rw [Hom.lie]
    exact apply_mem (Set.mem_image_of_mem _ hY) (ih hv)

/-- Containment in a truncated image bounds the image in a quotient.

Blueprint: harish_chandra.power_morphism
-/
theorem truncated_image_le {C U : Submodule ℂ V}
    (hc : ∀ w ∈ C, q w = 0) {d : ℕ}
    (h : U.map (power (σ '' R) d).mkQ ≤ C.map (power (σ '' R) d).mkQ) :
    U.map q.toLinearMap ≤ power (δ '' R) d := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨w,hw,he⟩ := h (show (power (σ '' R) d).mkQ v ∈
    U.map (power (σ '' R) d).mkQ from ⟨v,hv,rfl⟩)
  have hx : v - w ∈ power (σ '' R) d := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    rw [← Submodule.mkQ_apply,map_sub,he,sub_self]
  have hy : q (v-w) ∈ power (δ '' R) d := map_power_le q R d hx
  rwa [map_sub,hc _ hw,sub_zero] at hy

end Langlands.HarishChandra.Jacquet

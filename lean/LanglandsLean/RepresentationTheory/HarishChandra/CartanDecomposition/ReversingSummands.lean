import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Projection

/-! # The sign involution of a direct sum -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Parabolic

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The sign involution reverses every endomorphism interchanging the summands.

Blueprint: harish_chandra.reversing_summands
-/
theorem reversing_summands (K L : Submodule ℂ V) (hc : IsCompl K L) :
    ∃ θ : End ℂ V, Function.Involutive θ ∧ (∀ v ∈ K, θ v = v) ∧
      (∀ v ∈ L, θ v = -v) ∧
      ∀ D : End ℂ V, (∀ v ∈ K, D v ∈ L) → (∀ v ∈ L, D v ∈ K) →
        ∀ v, θ (D v) = -D (θ v) := by
  let π := L.projection K hc.symm
  let θ : End ℂ V := LinearMap.id - (π + π)
  have hk (v) (hv : v ∈ K) : θ v = v := by
    have he : π v = 0 := Submodule.projection_apply_of_mem_right hc.symm hv
    change v - (π v + π v) = v
    rw [he,add_zero,sub_zero]
  have hl (v) (hv : v ∈ L) : θ v = -v := by
    have he : π v = v := Submodule.projection_apply_of_mem_left hc.symm hv
    change v - (π v + π v) = -v
    rw [he,sub_add_eq_sub_sub,sub_self,zero_sub]
  have h (v : V) : v ∈ K ⊔ L := by rw [hc.sup_eq_top];exact Submodule.mem_top
  refine ⟨θ,?_,hk,hl,fun D hd he v ↦ ?_⟩
  · intro v
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (h v)
    rw [map_add,hk x hx,hl y hy,map_add,map_neg,hk x hx,hl y hy,neg_neg]
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (h v)
  rw [map_add,map_add,hl _ (hd x hx),hk _ (he y hy),map_add,hk x hx,hl y hy,
    map_add,map_neg,neg_add,neg_neg]

end Langlands.HarishChandra.Parabolic

import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.IwasawaGrading
import Mathlib.Tactic.Abel

/-! # Central directions in an Iwasawa decomposition -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical

namespace Langlands.HarishChandra.Osborne

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A central element is the sum of a compact element and a group invariant.

Blueprint: harish_chandra.cartan_centre
-/
theorem cartan_centre (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hf : ∀ x, θ x = x ↔ ∃ U, P.embedding U = x)
    (hz : ∀ x ∈ center ℂ g, θ x = -x → ∀ k, P.adjoint k x = x)
    (Z : g) (hZ : Z ∈ center ℂ g) :
    Z ∈ LinearMap.range P.embedding.toLinearMap ⊔ P.adjoint.invariants := by
  have ht : θ Z ∈ center ℂ g := by
    intro x
    have h : ⁅θ x,Z⁆ = 0 := hZ _
    rw [← hi x,← θ.map_lie,h,map_zero]
  have hm : Z + θ Z ∈ LinearMap.range P.embedding.toLinearMap :=
    (hf _).mp (by rw [map_add,hi,add_comm])
  have hn : Z - θ Z ∈ P.adjoint.invariants :=
    hz _ ((center ℂ g).sub_mem hZ ht) (by rw [map_sub,hi,neg_sub])
  have h := Submodule.mem_sup.mpr ⟨_,hm,_,hn,
    show Z + θ Z + (Z - θ Z) = (2 : ℂ) • Z by rw [two_smul];abel⟩
  exact (Submodule.smul_mem_iff _ two_ne_zero).mp h

end Langlands.HarishChandra.Osborne

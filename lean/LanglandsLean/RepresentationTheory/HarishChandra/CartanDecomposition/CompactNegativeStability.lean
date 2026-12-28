import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanWallRank
import Mathlib.Tactic.Abel

/-! # The compact action on the negative eigenspace -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [HasCentralRadical ℂ g] {P : HarishChandraPair K g}

set_option maxHeartbeats 1500000 in
/-- The full compact group preserves the negative summand in the derived ideal.

Blueprint: harish_chandra.compact_negative_stability
-/
theorem compact_negative_stability (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ U, θ (P.embedding U) = P.embedding U)
    (hk : ∀ x, θ x = x → ∃ U, P.embedding U = x)
    (hd : ∀ x, θ x = -x → x ∈ derivedSeries ℂ g 1) :
    (∀ x : g, ∃ U v, θ v = -v ∧ x = P.embedding U + v) ∧
    (∀ x, θ x = -x → ∀ y, θ y = -y → ∃ U, ⁅x,y⁆ = P.embedding U) ∧
    ∀ k, ∀ x, θ x = -x → θ (P.adjoint k x) = -P.adjoint k x := by
  have := P.finite
  have hs (x : g) : ∃ U v, θ v = -v ∧ x = P.embedding U + v := by
    obtain ⟨U,hU⟩ := hk ((2 : ℂ)⁻¹ • (x + θ x)) (by rw [map_smul,map_add,hi,add_comm])
    refine ⟨U,(2 : ℂ)⁻¹ • (x - θ x),?_,?_⟩
    · rw [map_smul,map_sub,hi,← smul_neg,neg_sub]
    · rw [hU,← smul_add,show x + θ x + (x - θ x) = x + x by abel,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]
  refine ⟨hs,fun x hx y hy ↦ ?_,fun k x hx ↦ ?_⟩
  · obtain ⟨U,hU⟩ := hk ⁅x,y⁆ (by rw [θ.map_lie,hx,hy,neg_lie,lie_neg,neg_neg])
    exact ⟨U,hU.symm⟩
  obtain ⟨U,y,hy,he⟩ := hs (P.adjoint k x)
  have hm : P.embedding U ∈ derivedSeries ℂ g 1 := by
    rw [eq_sub_of_add_eq he.symm]
    exact (derivedSeries ℂ g 1).sub_mem (Osborne.derived_compact P k x (hd x hx)) (hd y hy)
  have ho (z) (hz : θ z = -z) (V) : killingForm ℂ g (P.embedding V) z = 0 := by
    rw [killingForm,LieModule.traceForm_comm]
    exact cartan_wall_compact θ hθ hz V
  have hz : P.embedding U = 0 := by
    apply Osborne.derived_separation _ hm
    intro v
    obtain ⟨V,w,hw,rfl⟩ := hs v
    rw [map_add,LinearMap.add_apply,cartan_wall_compact θ hθ hw U,add_zero]
    obtain ⟨W,_,hW⟩ := P.equivariant k⁻¹ V
    rw [eq_sub_of_add_eq he.symm,map_sub,Osborne.killing_transport,← hW,ho _ hx,ho _ hy,sub_self]
  rwa [he,hz,zero_add]

end Langlands.HarishChandra.Parabolic

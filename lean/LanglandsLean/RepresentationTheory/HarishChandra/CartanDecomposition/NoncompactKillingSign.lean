import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactNegativeStability
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanCritical
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.TraceRealStructure

/-! # The noncompact sign by translation to the split subspace -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Jacquet

open Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K J g : Type*} [Group K] [Fintype J] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}
  (M : CompactRealForm P.group Z) {σ : g →ₗ⋆[ℂ] g}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1800000 in
/-- Reduce the sign on the entire real noncompact summand to its regular centralizer.

Blueprint: harish_chandra.noncompact_killing_sign
-/
theorem CompactRealForm.noncompact_nonnegative [HasCentralRadical ℂ g]
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ U, θ (P.embedding U) = P.embedding U)
    (hk : ∀ x, θ x = x → ∃ U, P.embedding U = x)
    (hd : ∀ x, θ x = -x → x ∈ derivedSeries ℂ g 1)
    (hz : ∀ x, P.embedding x ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (hσ : Function.Involutive σ) (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (hr : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j))
    (ha : ∀ k X, σ (P.adjoint (M.a k) X) = P.adjoint (M.a k) (σ X))
    {H : g} (hH : θ H = -H) (hH' : σ H = H)
    (hs : ∀ Y : g, θ Y = -Y → σ Y = Y → ⁅Y,H⁆ = 0 → 0 ≤ (killingForm ℂ g Y Y).re)
    {X : g} (hX : θ X = -X) (hX' : σ X = X) :
    0 ≤ (killingForm ℂ g X X).re := by
  have := P.finite
  let D := End.eigenspace θ.toLinearMap (-1)
  have ed (v) : v ∈ D ↔ θ v = -v := by
    rw [End.mem_eigenspace_iff,neg_one_smul]
    rfl
  obtain ⟨hdec,hbr,hstab⟩ := compact_negative_stability θ hi hθ hk hd
  have h₁ (x) : ∃ U v, v ∈ D ∧ x = P.embedding U + v := by
    obtain ⟨U,v,hv,h⟩ := hdec x
    exact ⟨U,v,(ed v).mpr hv,h⟩
  have h₂ (k : M.L) : σ (P.adjoint (M.a k)⁻¹ X) = P.adjoint (M.a k)⁻¹ X := by
    rw [← map_inv,ha,hX']
  obtain ⟨k,_,hc⟩ := M.commuting_maximum D h₁
    (fun v hv ↦ cartan_wall_compact θ hθ ((ed v).mp hv))
    (fun v hv w hw ↦ hbr _ ((ed v).mp hv) _ ((ed w).mp hw)) hz X H ((ed _).mpr hH)
    (fun k ↦ (ed _).mpr (hstab _ _ hX)) (by
      intro k j
      apply Complex.conj_eq_iff_im.mp
      exact trace_real_structure σ hσ
        ((ad ℂ g H).comp (ad ℂ g ⁅P.embedding (Z j),P.adjoint (M.a k)⁻¹ X⁆)) (fun v ↦ by
          simp only [LinearMap.comp_apply,ad_apply,hb,hH',h₂,hr]))
  have hp := hs _ (hstab _ _ hX) (h₂ k) hc
  rwa [Osborne.killing_transport,inv_inv,← End.mul_apply,← map_mul,
    mul_inv_cancel,map_one,End.one_apply] at hp

end Langlands.HarishChandra.Jacquet

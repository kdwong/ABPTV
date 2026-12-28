import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.HalfSumConjugation
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.TraceWithKernel
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.Unimodular

/-! # Preservation of the half trace by opposition -/

noncomputable section

open LieAlgebra Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {X l H : Type*} [AddCommGroup X] [Module ℝ X] [Group H] [LieRing l] [LieAlgebra ℂ l]
  {N M : Set l} {Z : Dual ℝ X → l} {ρ : X}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1100000 in
/-- The trace on the common centralizer is zero and the two opposite
actions have the same trace.

Blueprint: harish_chandra.opposition_half_sum
-/
theorem IsNilradicalHalfSum.opposition [HasCentralRadical ℂ l] (h : IsNilradicalHalfSum N Z ρ)
    (Q : HarishChandraPair H l) (k : H) (D : Dual ℝ X → Dual ℝ X)
    (hH : ∀ y, Q.adjoint k (Z y) = -Z (D y))
    (he : Submodule.span ℂ (Q.adjoint k '' N) = Submodule.span ℂ M)
    (ht : Submodule.span ℂ N ⊔ Submodule.span ℂ M ⊔ (⨅ y, LinearMap.ker (ad ℂ l (Z y))) = ⊤)
    (hd : Disjoint (Submodule.span ℂ N) (Submodule.span ℂ M))
    (hz : Disjoint (Submodule.span ℂ N ⊔ Submodule.span ℂ M)
      (⨅ y, LinearMap.ker (ad ℂ l (Z y)))) : ∀ y, D y ρ = y ρ := by
  have := Q.finite
  let f := (Q.adjoint k).comp (Submodule.span ℂ N).subtype
  have hf : Function.Injective f :=
    fun _ _ hv ↦ Subtype.ext ((PairEmbedding.inner Q k).faithful hv)
  have hfm : LinearMap.range f = Submodule.span ℂ M := by
    unfold f
    rw [LinearMap.range_comp,Submodule.range_subtype,Submodule.map_span,he]
  let e := (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hfm)
  have ef (v : Submodule.span ℂ N) : (e v).val = Q.adjoint k v.val := rfl
  intro y
  obtain ⟨A,ha,h₁⟩ := h (D y)
  obtain ⟨B,hb,h₂⟩ := h y
  have hm (v : Submodule.span ℂ M) : (e.conj B v).val = -(ad ℂ l (Z (D y))) v.val := by
    obtain ⟨u,rfl⟩ := e.surjective v
    change (e (B (e.symm (e u)))).val = -⁅Z (D y),(e u).val⁆
    rw [e.symm_apply_apply,ef,hb,Q.map_lie,hH,ef,neg_lie]
  have hr := trace_with_kernel _ _ _ ht hd hz (ad ℂ l (Z (D y))) (trace_ad_zero _)
    (fun v hv ↦ (Submodule.mem_iInf _).mp hv (D y)) A (e.conj B) ha hm
  rw [LinearMap.trace_conj'] at hr
  apply Complex.ofReal_injective
  rw [← h₁,hr,h₂]

end Langlands.HarishChandra.Parabolic

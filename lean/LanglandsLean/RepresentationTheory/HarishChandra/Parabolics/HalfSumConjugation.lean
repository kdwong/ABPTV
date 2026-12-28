import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.NilradicalHalfSum
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairConjugation

/-! # Change of minimal nilradical in a Levi -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Parabolic

variable {X l H : Type*} [AddCommGroup X] [Module ℝ X] [Group H] [LieRing l] [LieAlgebra ℂ l]
  {N M : Set l} {Z Z' : Dual ℝ X → l} {ρ : X}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Conjugating the nilradical and changing split coordinates preserve the half sum.

Blueprint: harish_chandra.half_sum_conjugation
-/
theorem IsNilradicalHalfSum.transport (h : IsNilradicalHalfSum N Z ρ)
    (Q : HarishChandraPair H l) (k : H) (D : Dual ℝ X → Dual ℝ X)
    (hD : Function.Surjective D) (hr : ∀ y, D y ρ = y ρ)
    (hH : ∀ y, Q.adjoint k (Z y) = Z' (D y))
    (he : Submodule.span ℂ (Q.adjoint k '' N) = Submodule.span ℂ M) :
    IsNilradicalHalfSum M Z' ρ := by
  let f := (Q.adjoint k).comp (Submodule.span ℂ N).subtype
  have hf : Function.Injective f :=
    fun _ _ hv ↦ Subtype.ext ((PairEmbedding.inner Q k).faithful hv)
  have hfm : LinearMap.range f = Submodule.span ℂ M := by
    unfold f
    rw [LinearMap.range_comp,Submodule.range_subtype,Submodule.map_span,he]
  let e := (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hfm)
  have ef (v : Submodule.span ℂ N) : (e v).val = Q.adjoint k v.val := rfl
  intro u
  obtain ⟨y,rfl⟩ := hD u
  obtain ⟨A,hA,ht⟩ := h y
  refine ⟨e.conj A,?_,by rw [LinearMap.trace_conj',ht,hr]⟩
  intro v
  obtain ⟨w,rfl⟩ := e.surjective v
  change (e (A (e.symm (e w)))).val = _
  rw [e.symm_apply_apply,ef,hA,Q.map_lie,hH,ef]

end Langlands.HarishChandra.Parabolic

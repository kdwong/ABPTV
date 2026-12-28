import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Trace

/-! # Comparing three traces by embedded invariant subspaces -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Parabolic

variable {V W U L : Type*}
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup L] [Module ℂ L]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Compute the trace on an invariant direct sum using the three embeddings.

Blueprint: harish_chandra.trace_direct_sum
-/
theorem trace_direct_sum (j : V →ₗ[ℂ] L) (k : W →ₗ[ℂ] L) (m : U →ₗ[ℂ] L)
    (hj : Function.Injective j) (hk : Function.Injective k) (hm : Function.Injective m)
    (h₀ : ∀ v w, j v = k w → j v = 0)
    (h : LinearMap.range m = LinearMap.range j ⊔ LinearMap.range k)
    (A : End ℂ V) (B : End ℂ W) (C : End ℂ U) (D : End ℂ L)
    (ha : ∀ v, j (A v) = D (j v)) (hb : ∀ w, k (B w) = D (k w))
    (hc : ∀ u, m (C u) = D (m u)) :
    LinearMap.trace ℂ U C = LinearMap.trace ℂ V A + LinearMap.trace ℂ W B := by
  let f := j.coprod k
  have hf : Function.Injective f := by
    refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_)
    rintro ⟨v,w⟩ h
    change j v + k w = 0 at h
    have hv : j v = 0 := h₀ v (-w) (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h)
    rw [hv,zero_add] at h
    exact Prod.ext (hj (hv.trans (map_zero j).symm)) (hk (h.trans (map_zero k).symm))
  have hfm : LinearMap.range f = LinearMap.range m := (LinearMap.range_coprod j k).trans h.symm
  let e := (LinearEquiv.ofInjective f hf).trans
    ((LinearEquiv.ofEq _ _ hfm).trans (LinearEquiv.ofInjective m hm).symm)
  have he (z : V × W) : m (e z) = j z.1 + k z.2 :=
    congrArg Subtype.val ((LinearEquiv.ofInjective m hm).apply_symm_apply
      ((LinearEquiv.ofEq _ _ hfm) (LinearEquiv.ofInjective f hf z)))
  have hC : C = e.conj (A.prodMap B) := by
    refine LinearMap.ext fun u ↦ ?_
    obtain ⟨z,rfl⟩ := e.surjective u
    apply hm
    change m (C (e z)) = m (e ((A.prodMap B) (e.symm (e z))))
    rw [e.symm_apply_apply,hc,he,he,map_add]
    exact congrArg₂ (· + ·) (ha z.1).symm (hb z.2).symm
  rw [hC,LinearMap.trace_conj',LinearMap.trace_prodMap']

end Langlands.HarishChandra.Parabolic

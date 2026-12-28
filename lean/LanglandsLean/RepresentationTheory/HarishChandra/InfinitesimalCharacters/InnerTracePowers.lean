import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InnerGroupCentre
import Mathlib.LinearAlgebra.Trace

/-! # Trace powers and the inner group -/

noncomputable section

open LieAlgebra Module UniversalEnvelopingAlgebra IsNilpotent

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {s V : Type*} [LieRing s] [LieAlgebra ℂ s]
  [AddCommGroup V] [Module ℂ V]
  (π : s →ₗ⁅ℂ⁆ End ℂ V)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "U" => UniversalEnvelopingAlgebra ℂ s

set_option maxHeartbeats 1350000 in
/-- The trace functional of a representation is fixed by an inner exponential.

Blueprint: harish_chandra.inner_trace_powers
-/
theorem trace_inner_exponential [Module ℚ s] (X : s) (hx : IsNilpotent (ad ℂ s X))
    (a : s →ₗ⁅ℂ⁆ s) (ha : ∀ Y, a Y = exp (ad ℂ s X) Y) (u : U) :
    LinearMap.trace ℂ V (lift ℂ π (lift ℂ ((ι ℂ).comp a) u)) =
      LinearMap.trace ℂ V (lift ℂ π u) := by
  obtain ⟨M,_,_,_,D,f,v,hd,hv,hf,he⟩ := enveloping_exp_lift X hx a ha u
  let t := (LinearMap.trace ℂ V).comp ((lift ℂ π).toLinearMap.comp f)
  have ht (w) : t (D w) = (0 : End ℂ ℂ) (t w) := by
    change LinearMap.trace ℂ V (lift ℂ π (f (D w))) = 0
    rw [hf,ad_apply,LieRing.of_associative_ring_bracket,map_sub,map_mul,map_mul,
      map_sub,LinearMap.trace_mul_comm,sub_self]
  rw [← hv,← he]
  exact nilpotent_exp_fixed hd t ht v rfl

set_option maxHeartbeats 1150000 in
/-- All moments of a finite representation are invariant under inner automorphisms.

Blueprint: harish_chandra.inner_trace_powers
-/
theorem inner_trace_powers (a : s ≃ₗ[ℂ] s) (ha : a ∈ innerGroup s) :
    ∀ H : s, ∀ m : ℕ, LinearMap.trace ℂ V ((π (a H)) ^ m) =
      LinearMap.trace ℂ V ((π H) ^ m) := by
  let _ : Module ℚ s := Module.compHom s (algebraMap ℚ ℂ)
  unfold innerGroup at ha
  induction ha using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨X,hx,he⟩ := ha
    have hb (Y Z : s) : a ⁅Y,Z⁆ = ⁅a Y,a Z⁆ := by
      rw [he,he,he,nilpotent_ad_bracket X hx]
    let e : s →ₗ⁅ℂ⁆ s := ⟨a.toLinearMap,fun {Y Z} ↦ hb Y Z⟩
    intro H m
    have h := trace_inner_exponential π X hx e he ((ι ℂ H) ^ m)
    rw [map_pow,lift_ι_apply,LieHom.comp_apply,map_pow (lift ℂ π),lift_ι_apply,map_pow (lift ℂ π),lift_ι_apply] at h
    exact h
  | one => exact fun _ _ ↦ rfl
  | mul a b _ _ ha hb => exact fun H m ↦ (ha (b H) m).trans (hb H m)
  | inv a _ ha =>
    intro H m
    have h := ha (a.symm H) m
    rw [a.apply_symm_apply] at h
    exact h.symm

end Langlands.HarishChandra

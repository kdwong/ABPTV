import Mathlib.Tactic.NoncommRing
import LanglandsLean.RepresentationTheory.HarishChandra.EnvelopingAlgebras.NilpotentExp
import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.DerivedCentre

/-! # Exponentials of inner derivations on the enveloping algebra -/

noncomputable section

open LieAlgebra Module UniversalEnvelopingAlgebra IsNilpotent
open scoped TensorProduct

namespace Langlands.HarishChandra

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

variable {s : Type u} [LieRing s] [LieAlgebra ℂ s] [Module ℚ s]
  (X : s) (hx : IsNilpotent (ad ℂ s X))
  (a : s →ₗ⁅ℂ⁆ s) (ha : ∀ Y, a Y = exp (ad ℂ s X) Y)

set_option quotPrecheck false
local notation "U" => UniversalEnvelopingAlgebra ℂ s
local notation "A" => ad ℂ U (ι ℂ X)
local notation "F" => lift ℂ ((ι ℂ).comp a)

include hx ha

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2900000 in
/-- A lift to a space with nilpotent infinitesimal action, compatible
with the induced automorphism of the enveloping algebra.

Blueprint: harish_chandra.enveloping_exp
-/
theorem enveloping_exp_lift (u : U) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module ℂ M) (_ : Module ℚ M)
      (D : End ℂ M) (f : M →ₗ[ℂ] U) (v : M), IsNilpotent D ∧ f v = u ∧
        (∀ w, f (D w) = A (f w)) ∧ ∀ w, f (exp D w) = F (f w) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι Y =>
    refine ⟨s,inferInstance,inferInstance,inferInstance,ad ℂ s X,(ι ℂ).toLinearMap,
      Y,hx,rfl,fun Z ↦ (ι ℂ).map_lie X Z,fun Z ↦ ?_⟩
    change ι ℂ (exp (ad ℂ s X) Z) = F (ι ℂ Z)
    rw [lift_ι_apply,LieHom.comp_apply,ha]
  | algebraMap r =>
    let f : ULift.{u} ℂ →ₗ[ℂ] U :=
      (Algebra.linearMap ℂ U).comp ULift.moduleEquiv.toLinearMap
    refine ⟨ULift.{u} ℂ,inferInstance,inferInstance,inferInstance,0,f,
      ULift.up r,⟨1,pow_one _⟩,rfl,fun z ↦ ?_,fun z ↦ ?_⟩
    · rw [LinearMap.zero_apply,map_zero,ad_apply,LieRing.of_associative_ring_bracket]
      exact (sub_eq_zero.mpr (Algebra.commutes z.down (ι ℂ X)).symm).symm
    · rw [exp_zero,End.one_apply]
      exact (AlgHom.commutes F z.down).symm
  | add u v hu hv =>
    obtain ⟨M,_,_,_,D,f,x,hd,rfl,hf,hf'⟩ := hu
    obtain ⟨N,_,_,_,E,g,y,he,rfl,hg,hg'⟩ := hv
    obtain ⟨h₁,h₂⟩ := nilpotent_exp_sum hd he
    refine ⟨M × N,inferInstance,inferInstance,inferInstance,D.prodMap E,
      f.coprod g,(x,y),h₁,rfl,fun z ↦ ?_,fun z ↦ ?_⟩
    · simp only [LinearMap.prodMap_apply,LinearMap.coprod_apply,hf,hg,map_add]
    · simp only [h₂,LinearMap.prodMap_apply,LinearMap.coprod_apply,hf',hg',map_add]
  | mul u v hu hv =>
    obtain ⟨M,_,_,_,D,f,x,hd,rfl,hf,hf'⟩ := hu
    obtain ⟨N,_,_,_,E,g,y,he,rfl,hg,hg'⟩ := hv
    obtain ⟨h₁,h₂⟩ := nilpotent_exp_tensor hd he
    let m := (LinearMap.mul' ℂ U).comp (TensorProduct.map f g)
    have hm (x y) : m (x ⊗ₜ[ℂ] y) = f x * g y := by simp [m]
    refine ⟨M ⊗[ℂ] N,inferInstance,inferInstance,inferInstance,D.rTensor N + E.lTensor M,
      m,x ⊗ₜ[ℂ] y,h₁,hm x y,?_,?_⟩
    · intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add _ _ ha hb => simp only [map_add,ha,hb]
      | tmul x y =>
        rw [LinearMap.add_apply,LinearMap.rTensor_tmul,LinearMap.lTensor_tmul,map_add,
          hm,hm,hm,hf,hg]
        simp only [ad_apply,LieRing.of_associative_ring_bracket]
        noncomm_ring
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | tmul x y => rw [h₂,hm,hm,hf',hg',map_mul]

/-- An ad-nilpotent exponential fixes the entire centre.

Blueprint: harish_chandra.enveloping_exp
-/
theorem enveloping_exp_centre (z : Subalgebra.center ℂ U) :
    F z.val = z.val := by
  obtain ⟨M,_,_,_,D,f,v,hd,hv,hf,he⟩ := enveloping_exp_lift X hx a ha z.val
  have hz : A (f v) = 0 := by
    rw [hv,ad_apply,LieRing.of_associative_ring_bracket,sub_eq_zero]
    exact Subalgebra.mem_center_iff.mp z.property _
  exact (congrArg F hv.symm).trans ((he v).symm.trans ((nilpotent_exp_fixed hd f hf v hz).trans hv))

end Langlands.HarishChandra

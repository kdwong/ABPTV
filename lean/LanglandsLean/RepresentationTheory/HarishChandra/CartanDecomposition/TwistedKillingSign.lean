import Mathlib.Algebra.Lie.Killing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! # The sign of the real part of the twisted Killing form -/

noncomputable section

open Module LieAlgebra
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Jacquet

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
  {σ : g →ₗ⋆[ℂ] g}

include hi

/-- The compact and noncompact signs give the twisted sign on the real form.

Blueprint: harish_chandra.twisted_killing_sign
-/
theorem twisted_real_sign (hc : ∀ x, σ (θ x) = θ (σ x))
    (hk : ∀ x, θ x = x → σ x = x → (killingForm ℂ g x x).re ≤ 0)
    (hp : ∀ x, θ x = -x → σ x = x → 0 ≤ (killingForm ℂ g x x).re)
    (x : g) (hx : σ x = x) : (killingForm ℂ g x (θ x)).re ≤ 0 := by
  have h₁ := hk (x + θ x) (by rw [map_add,hi,add_comm]) (by rw [map_add,hc,hx])
  have h₂ := hp (x - θ x) (by rw [map_sub,hi,neg_sub]) (by rw [map_sub,hc,hx])
  have h : killingForm ℂ g (θ x) x = killingForm ℂ g x (θ x) :=
    LieModule.traceForm_comm ℂ g g _ _
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,h,
    Complex.add_re,Complex.sub_re] at h₁ h₂
  linarith

/-- Real and imaginary parts give the same sign on the whole complexification.

Blueprint: harish_chandra.twisted_killing_sign
-/
theorem twisted_complex_sign (hs : Function.Involutive σ)
    (hr : ∀ x, σ x = x → (killingForm ℂ g x (θ x)).re ≤ 0)
    (x : g) : (killingForm ℂ g x (θ (σ x))).re ≤ 0 := by
  have h₁ := hr (x + σ x) (by rw [map_add,hs,add_comm])
  have h₂ := hr (Complex.I • (x - σ x))
    (by rw [map_smulₛₗ,map_sub,hs,Complex.conj_I,neg_smul,← smul_neg,neg_sub])
  have h : killingForm ℂ g (σ x) (θ x) = killingForm ℂ g x (θ (σ x)) := by
    have he := killingForm_of_equiv_apply θ (σ x) (θ x)
    rw [hi] at he
    exact he.symm.trans (LieModule.traceForm_comm ℂ g g _ _)
  rw [map_smul,map_smul,LinearMap.smul_apply,map_smul,smul_smul,Complex.I_mul_I,
    neg_one_smul] at h₂
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,h,
    Complex.neg_re,Complex.add_re,Complex.sub_re] at h₁ h₂
  linarith

end Langlands.HarishChandra.Jacquet

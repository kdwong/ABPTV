import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.InvariantHermitianForms
import Mathlib.LinearAlgebra.Dual.Defs

/-! # Positive semidefinite forms on an arbitrary complex vector space -/

noncomputable section

open Module
open scoped ComplexConjugate

namespace Langlands.HarishChandra

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {B : V →ₗ⋆[ℂ] Dual ℂ V}

/-- The zero vectors for a positive semidefinite Hermitian form are precisely
its radical. No norm on the vector space is needed.

Blueprint: harish_chandra.semidefinite_radical
-/
theorem zero_diagonal_iff_radical (hs : B.IsSymm) (hp : ∀ v, 0 ≤ (B v v).re) (v : V) :
    (B v v).re = 0 ↔ ∀ w, B v w = 0 := by
  refine ⟨fun h w ↦ ?_,fun h ↦ by rw [h,Complex.zero_re]⟩
  have hv : B v v = 0 := by
    have he : conj (B v v) = B v v := hs.eq v v
    have hi := congrArg Complex.im he
    rw [Complex.conj_im] at hi
    apply Complex.ext h
    rw [Complex.zero_im]
    linarith
  apply (hs.eq_iff).mpr
  by_contra hn
  let z := -(B w w + 1) / B w v
  have hz : z * B w v = -(B w w + 1) := div_mul_cancel₀ _ hn
  have hz' : conj z * B v w = -(B w w + 1) := by
    have ht := congrArg (conj : ℂ → ℂ) hz
    rw [map_mul,hs.eq,map_neg,map_add,hs.eq,map_one] at ht
    exact ht
  have ht := hp (w + z • v)
  rw [map_add B,LinearMap.add_apply,map_add,map_smul,map_smulₛₗ,LinearMap.smul_apply,
    map_add,map_smul,hv,smul_zero,add_zero] at ht
  simp only [smul_eq_mul,hz,hz',Complex.add_re,Complex.neg_re,Complex.one_re] at ht
  linarith [hp w]

/-- Positive semidefiniteness is strict on a nondegenerate quotient.

Blueprint: harish_chandra.semidefinite_radical
-/
theorem strict_positive_of_semidefinite (hs : B.IsSymm) (hp : ∀ v, 0 ≤ (B v v).re)
    (hn : B.Nondegenerate) (v : V) (hv : v ≠ 0) : 0 < (B v v).re :=
  (hp v).lt_of_ne (fun h ↦ hv (hn.1 v ((zero_diagonal_iff_radical hs hp v).mp h.symm)))

end Langlands.HarishChandra

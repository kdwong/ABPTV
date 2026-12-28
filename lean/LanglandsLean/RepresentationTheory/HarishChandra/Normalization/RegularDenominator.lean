import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularVectors
import Mathlib.Tactic.FieldSimp

/-! # A common denominator for the zeros of the normalizing coefficient -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {Ω V : Type*} [AddCommGroup V] [Module ℂ V]
  {R : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω} {x : Ω}

/-- The zero locus of the chosen coefficient is excluded by a single
denominator that is nonzero at the distinguished parameter.

Blueprint: harish_chandra.regular_denominator
-/
theorem normalizing_denominator (v : Ω → V)
    (h : ∃ U : Submodule ℂ V, Module.Finite ℂ U ∧ ∀ z, v z ∈ U)
    (hn : ∀ z ∈ S, v z ≠ 0) (c : Ω → ℂ)
    (hc : ∀ f : Dual ℂ V, ∃ p ∈ R, ∃ q ∈ R, p x ≠ 0 ∧
      ∀ z ∈ S, p z * f (v z) = q z * c z) :
    ∃ d ∈ R, d x ≠ 0 ∧ ∀ z ∈ S, c z = 0 → d z = 0 := by
  classical
  obtain ⟨n,e,l,he,_⟩ := finite_expansion v h 0
  choose p hp q _ h₀ hq using fun i ↦ hc (l i)
  refine ⟨∏ i, p i,R.prod_mem fun i _ ↦ hp i,?_,?_⟩
  · rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ h₀ i
  · intro z hz hz'
    rw [Finset.prod_apply]
    by_contra h'
    apply hn z hz
    have hl (i : Fin n) : l i (v z) = 0 := by
      have hne : p i z ≠ 0 := Finset.prod_ne_zero_iff.mp h' i (Finset.mem_univ _)
      exact (mul_eq_zero.mp (by rw [hq i z hz,hz',mul_zero] : p i z * l i (v z) = 0)).resolve_left hne
    exact (he z).trans (by simp only [hl,zero_smul,Finset.sum_const_zero])

/-- A zero of the original coefficient causes no change to the
cleared identities, even in several variables.

Blueprint: harish_chandra.regular_denominator
-/
theorem regular_ratio {c d f : Ω → ℂ}
    (hd : d ∈ R) (hn : d x ≠ 0) (hx : x ∈ S)
    (hz : ∀ z ∈ S, c z = 0 → d z = 0)
    (h : ∃ p ∈ R, ∃ q ∈ R, p x ≠ 0 ∧ ∀ z ∈ S, p z * f z = q z * c z) :
    HasRegularValue R S x (fun z ↦ (c x / c z) * f z) (f x) := by
  obtain ⟨p,hp,q,hq,hp₀,he⟩ := h
  refine ⟨d*p,R.mul_mem hd hp,d*(c x • q),R.mul_mem hd (R.smul_mem hq _),?_,?_,?_⟩
  · exact mul_ne_zero hn hp₀
  · intro z hs
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h₀ : c z = 0
    · simp only [hz z hs h₀,zero_mul]
    · calc
        _ = d z * (c x / c z) * (p z * f z) := by ring
        _ = _ := by rw [he z hs]; field_simp
  · simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,he x hx]
    rw [mul_comm (q x)]

end Langlands.HarishChandra

import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularValues
import Mathlib.Algebra.Polynomial.Roots

/-! # The algebra of polynomial functions on a spectral line -/

noncomputable section

open Polynomial Module

namespace Langlands.HarishChandra

local notation "R" => Algebra.adjoin ℂ (Set.range (fun l : Dual ℂ ℂ ↦ (l : ℂ → ℂ)))

/-- Agreement between the algebra of coefficients of affine induction
and the usual polynomial algebra on one variable.

Blueprint: harish_chandra.spectral_line
-/
theorem mem_polynomial_line (f : ℂ → ℂ) :
    f ∈ R ↔ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z := by
  constructor
  · intro hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨l, rfl⟩ := hf
      refine ⟨X * C (l 1), fun z ↦ ?_⟩
      rw [eval_mul, eval_X, eval_C]
      simpa only [smul_eq_mul, mul_one] using (map_smul l z (1 : ℂ))
    | algebraMap c => exact ⟨C c, fun z ↦ (eval_C (x := z)).symm⟩
    | add f g _ _ hf hg =>
      obtain ⟨p, hp⟩ := hf
      obtain ⟨q, hq⟩ := hg
      exact ⟨p+q, fun z ↦ by rw [Pi.add_apply, eval_add, hp, hq]⟩
    | mul f g _ _ hf hg =>
      obtain ⟨p, hp⟩ := hf
      obtain ⟨q, hq⟩ := hg
      exact ⟨p*q, fun z ↦ by rw [Pi.mul_apply, eval_mul, hp, hq]⟩
  · rintro ⟨p, hp⟩
    rw [funext hp]
    clear hp
    have hx : (fun z : ℂ ↦ z) ∈ R := Algebra.subset_adjoin ⟨LinearMap.id, rfl⟩
    induction p using Polynomial.induction_on with
    | C a =>
      simp only [eval_C]
      exact (R).algebraMap_mem a
    | add p q hp hq =>
      simp only [eval_add]
      exact (R).add_mem hp hq
    | monomial n a ih =>
      simp only [pow_succ, ← mul_assoc, eval_mul, eval_X] at ih ⊢
      exact (R).mul_mem ih hx

/-- Every infinite subset of the line determines a polynomial function.

Blueprint: harish_chandra.spectral_line
-/
theorem zero_on_infinite_line {S : Set ℂ} (hS : S.Infinite) (x : ℂ)
    (f : ℂ → ℂ) (hf : f ∈ R) (hz : ∀ z ∈ S, f z = 0) : f x = 0 := by
  obtain ⟨p, hp⟩ := (mem_polynomial_line f).mp hf
  have he : p = 0 := eq_of_infinite_eval_eq p 0 (hS.mono fun z h ↦
    (hp z).symm.trans ((hz z h).trans eval_zero.symm))
  rw [hp, he, eval_zero]

end Langlands.HarishChandra

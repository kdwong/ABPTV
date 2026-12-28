import LanglandsLean.RepresentationTheory.HarishChandra.Asymptotics.PolynomialEstimate

/-! # Rescaling generators of an affine algebra -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {R : Type*} [CommRing R] [Algebra ℂ R] {S : Set R}

/-- A finite set of generators can be chosen in the unit ball.

Blueprint: harish_chandra.bounded_generators
-/
theorem bounded_generators (h : Algebra.FiniteType ℂ R) (p : Seminorm ℂ R) :
    ∃ S : Set R, S.Finite ∧ Algebra.adjoin ℂ S = ⊤ ∧ ∀ x ∈ S, p x ≤ 1 := by
  obtain ⟨s,hs⟩ := h.out
  let a (x : R) := p x + 1
  have ha (x : R) : 0 < a x := add_pos_of_nonneg_of_pos (apply_nonneg _ _) zero_lt_one
  let f := fun x ↦ (a x : ℂ)⁻¹ • x
  refine ⟨f '' (s : Set R),s.finite_toSet.image _,?_,?_⟩
  · apply top_unique
    rw [← hs]
    refine Algebra.adjoin_le (fun x hx ↦ ?_)
    have h₀ : (a x : ℂ) ≠ 0 := by exact_mod_cast (ha x).ne'
    have h₁ : f x ∈ Algebra.adjoin ℂ (f '' (s : Set R)) :=
      Algebra.subset_adjoin ⟨x,hx,rfl⟩
    have h₂ := (Algebra.adjoin ℂ (f '' (s : Set R))).smul_mem h₁ (a x : ℂ)
    unfold f at h₂
    rw [smul_smul,mul_inv_cancel₀ h₀,one_smul] at h₂
    exact h₂
  rintro _ ⟨x,_,rfl⟩
  unfold f
  rw [map_smul_eq_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (ha x).le,
    inv_mul_le_iff₀ (ha x),mul_one]
  exact le_add_of_nonneg_right zero_le_one

/-- Submultiplicativity bounds all monomials.

Blueprint: harish_chandra.bounded_generators
-/
theorem bounded_monomials {p : Seminorm ℂ R} (h₁ : p 1 ≤ 1)
    (hm : ∀ x y, p (x*y) ≤ p x * p y) (hs : ∀ x ∈ S, p x ≤ 1)
    (w : List R) (hw : ∀ x ∈ w, x ∈ S) : p w.prod ≤ 1 := by
  induction w with
  | nil => exact h₁
  | cons x w ih =>
    rw [List.prod_cons]
    exact (hm _ _).trans (mul_le_one₀ (hs _ (hw _ (List.mem_cons_self ..)))
      (apply_nonneg _ _) (ih fun a h ↦ hw _ (List.mem_cons_of_mem x h)))

end Langlands.HarishChandra.Jacquet

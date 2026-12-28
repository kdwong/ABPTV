import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteRegularSpan
import LanglandsLean.RepresentationTheory.HarishChandra.Families.PolynomialVectors

/-! # Constant terms of regular polynomial expressions -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  {T : End ℂ M} {F : Submodule ℂ M}

/-- Finite systems with regular inhomogeneous terms and polynomial right hand sides.

Blueprint: harish_chandra.polynomial_reduction
-/
theorem regularSpan.absorb_regular {A : Submodule ℂ M} [Module.Finite ℂ A]
    (h : A ≤ regularSpan T F ⊔ (regularSpan T A).map T) : A ≤ regularSpan T F := by
  rw [sup_comm] at h
  obtain ⟨W,hW,hw,hA⟩ := regularSpan.finite_cover T h
  rw [sup_comm] at hA
  have h₁ : W ≤ regularSpan T F ⊔ W.map T := hw.trans (sup_le hA le_sup_right)
  have h₂ : W.map T ≤ regularSpan T F :=
    (Submodule.map_mono (regularSpan.absorb h₁)).trans regularSpan.stable
  exact hA.trans (sup_le le_rfl h₂)

namespace polynomialVectors

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (g : (ℂ → V) →ₗ[ℂ] M) (f : V →ₗ[ℂ] M)
  (hg : ∀ x : ℂ → V, g (fun t ↦ t • x t) = T (g x))
  (hf : ∀ v, g (fun _ ↦ v) = f v)

include hg hf

/-- A polynomial expression takes values in the regular span of its coefficients.

Blueprint: harish_chandra.polynomial_reduction
-/
theorem linear_value {x : ℂ → V} (h : x ∈ polynomialVectors V) :
    g x ∈ regularSpan T (LinearMap.range f) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n,v,rfl⟩ := h
    induction n with
    | zero =>
      simp only [pow_zero,one_smul,hf]
      exact regularSpan.le (LinearMap.mem_range_self f v)
    | succ n ih =>
      simp only [pow_succ',mul_smul]
      rw [hg (fun t ↦ t ^ n • v)]
      exact regularSpan.stable (Submodule.mem_map_of_mem ih)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- On a finite-dimensional summand it suffices to lift each vector separately.

Blueprint: harish_chandra.polynomial_reduction
-/
theorem reduce_finite [Module.Finite ℂ V]
    (h : ∀ v, ∃ x ∈ polynomialVectors V, x 0 = v ∧ g x ∈ regularSpan T F) :
    LinearMap.range f ≤ regularSpan T F := by
  apply regularSpan.absorb_regular
  rintro _ ⟨v,rfl⟩
  obtain ⟨x,hx,hx₀,hgx⟩ := h v
  obtain ⟨y,hy,hey⟩ := divide hx
  have he : x = (fun _ ↦ v) + (fun t ↦ t • y t) := by
    rw [← hx₀]
    exact funext hey
  rw [he,map_add,hf,hg] at hgx
  exact Submodule.mem_sup.mpr ⟨_,hgx,_,Submodule.neg_mem _
    (Submodule.mem_map_of_mem (linear_value g f hg hf hy)),by rw [← sub_eq_add_neg,
      add_sub_cancel_right]⟩

end polynomialVectors

end Langlands.HarishChandra

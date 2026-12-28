import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ResolventBound
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Group.Submonoid.Membership

/-! # A uniform estimate on polynomials in algebra generators -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {R : Type*} [CommRing R] [Algebra ℂ R] {S : Set R}

/-- Bounds on all monomials of degree at most d imply a bound on f.

Blueprint: harish_chandra.polynomial_estimate
-/
def PolynomialEstimate (S : Set R) (f : R) (d : ℕ) (C : ℝ) : Prop :=
  ∀ (q : Seminorm ℂ R) (t : ℝ), 0 ≤ t →
    (∀ w : List R, (∀ x ∈ w, x ∈ S) → w.length ≤ d → q w.prod ≤ t) →
    q f ≤ C * t

/-- Increasing both bounds preserves an estimate.

Blueprint: harish_chandra.polynomial_majorant
-/
theorem PolynomialEstimate.mono {f : R} {d e : ℕ} {C D : ℝ}
    (h : PolynomialEstimate S f d C) (hd : d ≤ e) (hc : C ≤ D) :
    PolynomialEstimate S f e D := fun q t ht hw ↦
  (h q t ht fun w h₀ h₁ ↦ hw w h₀ (h₁.trans hd)).trans (mul_le_mul_of_nonneg_right hc ht)

/-- Each element of the algebra has an estimate of some degree.

Blueprint: harish_chandra.polynomial_majorant
-/
theorem polynomial_majorant (hS : Algebra.adjoin ℂ S = ⊤) (f : R) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ PolynomialEstimate S f d C := by
  have hm : f ∈ Submodule.span ℂ (Submonoid.closure S : Set R) := by
    rw [← Algebra.adjoin_eq_span,hS]
    trivial
  induction hm using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w,hw,rfl⟩ := Submonoid.exists_list_of_mem_closure hf
    exact ⟨w.length,1,zero_le_one,fun _ t _ h ↦ by rw [one_mul]; exact h w hw le_rfl⟩
  | zero => exact ⟨0,0,le_rfl,fun q t _ _ ↦ by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨d,C,hC,hf⟩ := hf
    obtain ⟨e,D,hD,hg⟩ := hg
    refine ⟨max d e,C+D,add_nonneg hC hD,fun q t ht hw ↦ ?_⟩
    rw [add_mul]
    exact (map_add_le_add q f g).trans (add_le_add
      (hf.mono (le_max_left _ _) le_rfl q t ht hw)
      (hg.mono (le_max_right _ _) le_rfl q t ht hw))
  | smul z f _ hf =>
    obtain ⟨d,C,hC,hf⟩ := hf
    refine ⟨d,‖z‖ * C,mul_nonneg (norm_nonneg _) hC,fun q t ht hw ↦ ?_⟩
    rw [map_smul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf q t ht hw) (norm_nonneg _)

/-- A simultaneous estimate for finitely many elements.

Blueprint: harish_chandra.polynomial_majorant
-/
theorem finite_majorant (hS : Algebra.adjoin ℂ S = ⊤) {L : Set R} (hL : L.Finite) :
    ∃ (d : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ f ∈ L, PolynomialEstimate S f d C := by
  classical
  induction L, hL using Set.Finite.induction_on with
  | empty => exact ⟨0,1,le_rfl,by simp⟩
  | @insert f L _ _ ih =>
    obtain ⟨d,C,hC,hL⟩ := ih
    obtain ⟨e,D,_,hf⟩ := polynomial_majorant hS f
    refine ⟨max d e,max C D,hC.trans (le_max_left _ _),?_⟩
    rintro g (rfl | hg)
    · exact hf.mono (le_max_right _ _) (le_max_right _ _)
    exact (hL g hg).mono (le_max_left _ _) (le_max_left _ _)

end Langlands.HarishChandra.Jacquet

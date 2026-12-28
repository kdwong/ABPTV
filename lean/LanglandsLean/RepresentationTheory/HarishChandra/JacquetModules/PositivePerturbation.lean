import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPositive

/-! # A positive perturbation of a grading on a face -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]

/-- The root vectors are taken in a simultaneous eigenbasis.
The wall grading itself can vanish on Levi roots.

Blueprint: harish_chandra.positive_perturbation
-/
structure PositivePerturbation (N : Set g) (a b : g) : Prop where
  commute : ⁅a,b⁆ = 0
  wall : ∀ Y ∈ N, ∃ c : ℝ, 0 ≤ c ∧ ⁅a,Y⁆ = (c : ℂ) • Y
  interior : ∀ Y ∈ N, ∃ c : ℝ, 0 < c ∧ ⁅b,Y⁆ = (c : ℂ) • Y

variable {N : Set g} {a b : g} (h : PositivePerturbation N a b)
  (σ : g →ₗ⁅ℂ⁆ End ℂ V)

include h

/-- Every positive value of the parameter belongs to the open chamber.

Blueprint: harish_chandra.positive_perturbation
-/
theorem PositivePerturbation.positive {t : ℝ} (ht : 0 < t) :
    ∀ Y ∈ N, ∃ c : ℝ, 0 < c ∧ ⁅a + (t : ℂ) • b,Y⁆ = (c : ℂ) • Y := by
  intro Y hy
  obtain ⟨c,hc,he⟩ := h.wall _ hy
  obtain ⟨d,hd,hf⟩ := h.interior _ hy
  refine ⟨c + t * d,add_pos_of_nonneg_of_pos hc (mul_pos ht hd),?_⟩
  rw [add_lie,smul_lie,he,hf,Complex.ofReal_add,Complex.ofReal_mul,add_smul,smul_smul]

/-- The action of the boundary element preserves the filtration.

Blueprint: harish_chandra.positive_perturbation
-/
theorem PositivePerturbation.stable (n : ℕ) :
    power (σ '' N) n ≤ (power (σ '' N) n).comap (σ a) := by
  apply Jacquet.stable
  rintro _ ⟨Y,hy,rfl⟩
  obtain ⟨c,_,he⟩ := h.wall _ hy
  have he' := σ.map_lie a Y
  rw [he,map_smul,Ring.lie_def] at he'
  rw [← he']
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Y,hy,rfl⟩)

/-- The two represented gradings commute.

Blueprint: harish_chandra.positive_perturbation
-/
theorem PositivePerturbation.actions_commute (v : V) : σ a (σ b v) = σ b (σ a v) := by
  have he := σ.map_lie a b
  rw [h.commute,map_zero,Ring.lie_def] at he
  exact LinearMap.congr_fun (sub_eq_zero.mp he.symm) v

end Langlands.HarishChandra.Jacquet

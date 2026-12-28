import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PowersMorphism
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetTorsion
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPolynomial

/-! # Transporting polynomial tests for torsion functionals -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V W E ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E]
  {σ : ι → End ℂ V} {δ : ι → End ℂ W} {A : End ℂ V} {B : End ℂ W}
  {q : V →ₗ[ℂ] E} {r : W →ₗ[ℂ] E} {χ : ℂ}

/-- Torsion tests descend under an evaluation-preserving surjection.

Blueprint: harish_chandra.transport_torsion_tests
-/
theorem transport_torsion_tests (α : V →ₗ[ℂ] W) (hs : Function.Surjective α)
    (hσ : ∀ X v, α (σ X v) = δ X (α v)) (hA : ∀ v, α (A v) = B (α v))
    (he : ∀ v, r (α v) = q v)
    (ht : ∀ f ∈ torsion (Set.range σ), ∃ p : Polynomial ℂ,
      (∀ t : ℝ, 0 ≤ t → p.eval (χ - t) ≠ 0) ∧ ∀ v, q v = 0 → f (aeval A p v) = 0) :
    ∀ f ∈ torsion (Set.range δ), ∃ p : Polynomial ℂ,
      (∀ t : ℝ, 0 ≤ t → p.eval (χ - t) ≠ 0) ∧ ∀ w, r w = 0 → f (aeval B p w) = 0 := by
  intro f hf
  obtain ⟨j,hj⟩ := mem_torsion.mp hf
  obtain ⟨p,hp,hp'⟩ := ht (f.comp α) (mem_torsion.mpr
    ⟨j,fun v hv ↦ hj _ (map_power_range_le hσ j (Submodule.mem_map_of_mem hv))⟩)
  refine ⟨p,hp,fun w hw ↦ ?_⟩
  obtain ⟨v,rfl⟩ := hs w
  rw [he] at hw
  rw [← polynomial_intertwine hA]
  exact hp' v hw

end Langlands.HarishChandra.Jacquet

import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteCoinvariants
import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.TruncatedTests
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PolynomialGraph
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Monoform

/-! # Monoformness via the torsion part of the full dual -/

noncomputable section

open Module Polynomial Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {D E u Γ : Type*} [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  [Monoid Γ] {π : Representation ℂ Γ D} {A : End ℂ D} {q : D →ₗ[ℂ] E}
  {χ : ℂ}

/-- Individual annihilators on the torsion dual suffice for monoformness.

Blueprint: harish_chandra.monoform_tests
-/
theorem monoform_of_tests [Nontrivial D]
    (hE : ∀ U : Subrepresentation π, U ≠ ⊥ → ∀ z, ∃ v ∈ U, q v = z)
    (σ : u →ₗ⁅ℂ⁆ End ℂ D) (hg : IsFinitelyGeneratedLieAction σ)
    (hσ : Set.range σ ⊆ Set.range π) (ha : A ∈ Set.range π)
    (hq : ∀ v, q (A v) = χ • q v)
    (hz : (power (Set.range σ) 1).map q ≠ ⊤)
    (ht : ∀ f ∈ torsion (Set.range σ), ∃ p : Polynomial ℂ,
      (∀ t : ℝ, 0 ≤ t → p.eval (χ - t) ≠ 0) ∧ ∀ v, q v = 0 → f (aeval A p v) = 0) :
    IsMonoform π := by
  have hU : ∀ v ∈ LinearMap.ker q, A v ∈ LinearMap.ker q := by
    intro v hv
    rw [LinearMap.mem_ker,hq,LinearMap.mem_ker.mp hv,smul_zero]
  have hh : torsion (Set.range σ) ≤ testSpace χ hU := fun f hf ↦ ht f hf
  obtain ⟨b,hb,hk⟩ := truncated_polynomials hU (finite_truncation σ hg) hh
  exact monoform_iff_graph.mpr ⟨inferInstance,fun R hr hi _ hv hv' ↦
    graph_zero_of_polynomials hE σ hg hσ ha hq hz b hb hk R hr hi hv hv'⟩

end Langlands.HarishChandra.Jacquet

import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PolynomialGraph
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetProjection
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEstimate
import Mathlib.RepresentationTheory.Subrepresentation

/-! # A morphism on a submodule with nonzero kernel is zero -/

noncomputable section

open Module Polynomial Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {D E u Γ : Type*} [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  [Monoid Γ] {π : Representation ℂ Γ D} {A : End ℂ D} {q : D →ₗ[ℂ] E}
  {χ : ℂ} {N : Set (End ℂ D)}

set_option maxHeartbeats 750000 in
/-- The graph of a morphism from a submodule to the ambient module.
A single nonzero kernel vector forces the whole morphism to vanish.

Blueprint: harish_chandra.jacquet_graph_zero
-/
theorem graph_zero
    (hE : ∀ U : Subrepresentation π, U ≠ ⊥ → ∀ z, ∃ v ∈ U, q v = z)
    (σ : u →ₗ⁅ℂ⁆ End ℂ D) (hg : IsFinitelyGeneratedLieAction σ)
    (hσ : Set.range σ ⊆ Set.range π) (ha : A ∈ Set.range π)
    (hq : ∀ v, q (A v) = χ • q v)
    (hz : (power (Set.range σ) 1).map q ≠ ⊤)
    (hn : N ⊆ Set.range σ) {S : Finset ℝ}
    (hs : ∀ c ∈ S, 0 < c)
    (hN : ∀ Y ∈ N, ∃ c ∈ S, ∀ v, A (Y v) - Y (A v) = (c : ℂ) • Y v)
    (hb : ExcludesRay A N χ (LinearMap.ker q))
    (R : Submodule ℂ (D × D))
    (hr : ∀ d x y, (x,y) ∈ R → (π d x,π d y) ∈ R)
    (hi : ∀ y, (0,y) ∈ R → y = 0) {v : D} (hv : v ≠ 0) (hv' : (v,0) ∈ R)
    (x y : D) (hxy : (x,y) ∈ R) : y = 0 := by
  obtain ⟨p,hp,ht⟩ := hb
  obtain ⟨b,hb,hk,_⟩ := normalized_polynomials hN hs hq p hp (fun _ h ↦ ht _ h)
  have hk' (n : ℕ) (z : D) (he : q z = 0) : aeval A (b n) z ∈ power (Set.range σ) n :=
    power_mono_span (Submodule.span_mono hn) n (hk n z he)
  exact graph_zero_of_polynomials hE σ hg hσ ha hq hz b hb hk' R hr hi hv hv' x y hxy

end Langlands.HarishChandra.Jacquet

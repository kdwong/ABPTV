import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.IwasawaGrading
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.BoundedExponents
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.OrdinaryPolynomial
import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.GradedLayers
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteCoinvariants

/-! # Annihilators with bounded roots for ordinary exponents -/

noncomputable section

open LieAlgebra Module Polynomial Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g u V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} [HasCentralRadical ℂ g]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {i : u →ₗ⁅ℂ⁆ g} {a : Submodule ℂ g} {H : g} {B : Finset g}
  {b c : ℝ} (hI : Osborne.IsIwasawa P i a H B)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include hI in
/-- On a Harish-Chandra module the ordinary exponent bounds give a
polynomial annihilator with all roots in the same strip.

Blueprint: harish_chandra.bounded_polynomial
-/
theorem HasBoundedExponents.annihilator (hb : HasBoundedExponents ρ σ i H b c)
    (h : IsHarishChandraModule P ρ σ) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧
      (∀ v, aeval (σ H) p v ∈ power (σ '' (B : Set g)) 1) ∧
      ∀ z : ℂ, p.eval z = 0 → b ≤ z.re ∧ z.re ≤ c := by
  have := P.finite
  have hf := finite_coinvariants _ (hI.good h).finite
  rw [hI.powers σ] at hf
  obtain ⟨S,_,hS⟩ := hI.weights σ
  obtain ⟨p,hp,ha,hm⟩ := ordinary_polynomial (A := σ H) (U := power (σ '' (B : Set g)) 1)
    (fun _ hv ↦ grading_stable hS 1 hv)
  refine ⟨p,hp,ha,fun z hz ↦ ?_⟩
  obtain ⟨f,hf₀,hu,he⟩ := (hm z).mp hz
  refine hb ⊤ f z ?_ (fun Y v _ ↦ hu _ ?_) (fun v _ ↦ he v)
  · by_contra! hh
    exact hf₀ (LinearMap.ext fun v ↦ hh v Submodule.mem_top)
  rw [← hI.powers σ]
  exact apply_mem (Set.mem_range_self (f := σ.comp i) Y)
    (show v ∈ power (Set.range (σ.comp i)) 0 from Submodule.mem_top)

end Langlands.HarishChandra.Jacquet

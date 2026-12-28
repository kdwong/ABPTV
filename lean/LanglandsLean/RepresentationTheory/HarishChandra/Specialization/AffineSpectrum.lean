import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.PowerSpecialization
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.OrdinaryFactors
import LanglandsLean.RepresentationTheory.HarishChandra.Families.FactorSections
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ShiftedFactors

/-! # Specialization of ordinary exponents from affine families -/

noncomputable section

open Module Polynomial Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V u : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  {σ : ℂ → u →ₗ⁅ℂ⁆ End ℂ V} {A : ℂ → End ℂ V}
  {R : Set u} {S : Finset ℝ}

local notation "PV" => PolynomialModule ℂ V
local notation "ev" => PolynomialModule.eval (R := ℂ) (M := V)

set_option maxHeartbeats 1350000 in
/-- Only ordinary eigenforms on an uncountable set of parameters are needed.
The auxiliary grading is strictly positive, the grading tested may have zero weights.

Blueprint: harish_chandra.affine_spectrum
-/
theorem affine_spectrum
    (hg : IsFinitelyGeneratedLieAction (σ 0))
    (hσ : ∀ Y z, σ z Y = σ 0 Y + z • (σ 1 Y - σ 0 Y))
    (hA : ∀ z, A z = A 0 + z • (A 1 - A 0))
    (hr : Submodule.span ℂ R = ⊤)
    (h : ∀ Y ∈ R, ∃ t ∈ S, ∀ z v, A z (σ z Y v) - σ z Y (A z v) = (t : ℂ) • σ z Y v)
    {ε : ℝ} (hS : ∀ t ∈ S, ε ≤ t) (he : 0 < ε)
    {B : ℂ → End ℂ V} (hB : ∀ z, B z = B 0 + z • (B 1 - B 0))
    {R' : Set u} {S' : Finset ℝ} (hr' : Submodule.span ℂ R' = ⊤)
    (h' : ∀ Y ∈ R', ∃ t ∈ S', ∀ z v, B z (σ z Y v) - σ z Y (B z v) = (t : ℂ) • σ z Y v)
    (hS' : ∀ t ∈ S', 0 ≤ t)
    {ι : Type*} [Countable ι] (a b : ι → ℂ) {χ : ℂ} (ha : ∀ i (t : ℝ), 0 ≤ t → χ - t ≠ a i)
    {D : Set ℂ} (hD : ¬D.Countable) (hfin : ∀ z ∈ D, IsFinitelyGeneratedLieAction (σ z))
    (ho : ∀ z ∈ D, ∀ (μ : ℂ) (f : Dual ℂ V), f ≠ 0 →
      (∀ v ∈ power (Set.range (σ z)) 1, f v = 0) →
      (∀ v, f (B z v) = μ • f v) → ∃ i, μ = a i + z * b i) (j : ℕ) :
    ∃ p : Polynomial ℂ, (∀ t : ℝ, 0 ≤ t → p.eval (χ - t) ≠ 0) ∧
      ∀ v, aeval (B 0) p v ∈ power (Set.range (σ 0)) j := by
  obtain ⟨d,hd⟩ := power_specialization hg hσ hA hr h hS he j
  let a' (i : ι × List ↥S') := a i.1 + (((i.2.map Subtype.val).sum : ℝ) : ℂ)
  let b' (i : ι × List ↥S') := b i.1
  let P := fun z L ↦ ∀ v, aeval (B z) (affineFactors a' b' L z) v ∈ power (Set.range (σ z)) d
  have hx (z) (hz : z ∈ D) : ∃ L, P z L := by
    have := finite_truncation (σ z) (hfin z hz) d
    have h₁ : ∀ Y ∈ R', ∃ t ∈ S', ∀ v, B z (σ z Y v) - σ z Y (B z v) =
        (t : ℂ) • σ z Y v := by
      intro Y hY
      obtain ⟨t,ht,ht'⟩ := h' Y hY
      exact ⟨t,ht,ht' z⟩
    exact ordinary_factors a' b' z (stable_spanning h₁ hr' d)
      (shifted_factors hr' h₁ a b z (ho z hz) d)
  obtain ⟨L,hL⟩ := uncountable_choice hD P hx
  refine ⟨affineFactors a' b' L 0,fun t ht ↦ factors_nonzero ?_ _ _,fun v ↦ ?_⟩
  · intro i hi
    have hs (l : List ↥S') : 0 ≤ (l.map Subtype.val).sum := by
      induction l with
      | nil => exact le_rfl
      | cons y l ih => exact add_nonneg (hS' y.val y.property) ih
    apply ha i.1 (t + (i.2.map Subtype.val).sum) (add_nonneg ht (hs _))
    rw [Complex.ofReal_add,← sub_sub,hi]
    exact add_sub_cancel_right _ _
  obtain ⟨f,hf⟩ := factor_sections hB a' b' L v
  rw [← hf]
  exact hd f _ hL fun z hz ↦ (hf z).symm ▸ hz.2 v

end Langlands.HarishChandra.Jacquet

import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylOperators
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Tactic

/-!
# Ordered compositions of simple intertwining operators

The home entry is `unitary_shimura.petite_intertwining_formula`.
The first root in a list acts first. The parameter in each later factor is
transformed by the preceding coreflections. An ordered composition of supplied
simple operators is not a definition of the standard operator for a Weyl element.
The identification with that operator uses the explicitly assumed factorization
theorem (13.12).
-/

noncomputable section

open Filter Set
open scoped Topology

namespace Langlands.RealCoveringGroups

variable {F E Γ ι X Y : Type*} [Field F] [Algebra ℚ F]
  [AddCommGroup E] [Module F E] [Monoid Γ]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]

/-- The ordered composition of the supplied simple intertwining operators,
with each later parameter transformed by the preceding coreflections.

Blueprint: unitary_shimura.petite_intertwining_formula
-/
def intertwinerWordOperator (P : RootPairing ι ℚ X Y)
    (S : ι → F → Module.End F E) : List ι → (Y →ₗ[ℚ] F) → Module.End F E
  | [], _ => 1
  | i :: word, ν =>
    intertwinerWordOperator P S word (ν.comp (P.coreflection i).toLinearMap) *
      S i (ν (P.coroot i))

/-- Equality of the simple ordinary factors gives equality of their complete
ordered compositions on the stated ordinary domain.

Blueprint: unitary_shimura.petite_intertwining_formula
-/
theorem intertwinerWordOperator_eq_weylWordOperator
    (P : RootPairing ι ℚ X Y) (σ : Representation F Γ E)
    (s : ι → Γ) (τ : ι → ℚ) (S : ι → F → Module.End F E)
    (hS : ∀ i z, 1 + algebraMap ℚ F (τ i) * z ≠ 0 →
      S i z = normalizedWeylFactor (σ (s i)) (algebraMap ℚ F (τ i) * z))
    (word : List ι) (ν : Y →ₗ[ℚ] F) (hν : WeylWordRegular P τ word ν) :
    intertwinerWordOperator P S word ν = weylWordOperator P σ s τ word ν := by
  induction word generalizing ν with
  | nil => rfl
  | cons i word ih =>
    obtain ⟨hden, htail⟩ := hν
    simp only [intertwinerWordOperator, weylWordOperator]
    rw [ih _ htail, hS i _ hden]

section ComplexLines

variable {E Γ : Type*} [AddCommGroup E] [Module ℂ E] [Monoid Γ]

/-- An affine denominator is nonzero on a punctured neighborhood of every
point unless it is identically zero; the constant term here is one. -/
theorem eventually_ne_zero_one_add_mul (a z : ℂ) :
    ∀ᶠ t in 𝓝[≠] z, 1 + t * a ≠ 0 := by
  by_cases hz : 1 + z * a = 0
  · have ha : a ≠ 0 := by
      intro ha
      simp [ha] at hz
    filter_upwards [self_mem_nhdsWithin] with t ht
    intro htzero
    apply ht
    apply mul_right_cancel₀ ha
    linear_combination htzero - hz
  · have hc : ContinuousAt (fun t : ℂ ↦ 1 + t * a) z := by fun_prop
    exact (hc.tendsto.eventually (eventually_ne_nhds hz)).filter_mono nhdsWithin_le_nhds

/-- Every complex line through zero meets the excluded hyperplanes in at most
finitely many points. In particular the ordinary domain contains a punctured
neighborhood of every point of that line.

Blueprint: unitary_shimura.petite_intertwining_formula
-/
theorem weylWordRegular_smul_eventually (P : RootPairing ι ℚ X Y)
    (τ : ι → ℚ) (word : List ι) (ν : Y →ₗ[ℚ] ℂ) (z : ℂ) :
    ∀ᶠ t in 𝓝[≠] z, WeylWordRegular P τ word (t • ν) := by
  induction word generalizing ν with
  | nil => exact Filter.Eventually.of_forall fun _ ↦ trivial
  | cons i word ih =>
    have hden := eventually_ne_zero_one_add_mul
      ((τ i : ℂ) * ν (P.coroot i)) z
    have htail := ih (ν.comp (P.coreflection i).toLinearMap)
    filter_upwards [hden, htail] with t ht htail
    constructor
    · simpa [mul_assoc, mul_left_comm, mul_comm] using ht
    · simpa only [LinearMap.smul_comp] using htail

end ComplexLines
end Langlands.RealCoveringGroups

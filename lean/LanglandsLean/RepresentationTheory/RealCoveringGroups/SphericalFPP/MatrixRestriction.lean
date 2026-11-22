import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.Factors
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Matrix.PosDef

/-! # Restriction of the original long form to Cartan matrices

An isometric Cartan embedding transfers Hermitian symmetry and
nonnegativity of the original multiplicity form. Simple restrictions
compose in the prescribed order. These assertions belong to task 11.
-/

noncomputable section

open Matrix
open scoped ComplexOrder

namespace Langlands.RealCoveringGroups

variable {n M ι : Type*} [Fintype n] [DecidableEq n]
  [AddCommGroup M] [Module ℂ M]

/-- Restrictions of the simple standard operators compose on the
embedded Cartan without any condition on its complement. -/
theorem matrix_list_operator_on_embedding
    (J : (n → ℂ) →ₗ[ℂ] M) (l : List ι)
    (Q : ι → Module.End ℂ M) (R : ι → Matrix n n ℂ)
    (hQ : ∀ i ∈ l, ∀ x, Q i (J x) = J (R i *ᵥ x)) (x : n → ℂ) :
    (l.map Q).prod (J x) = J ((l.map R).prod *ᵥ x) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [ih (fun k hk ↦ hQ k (List.mem_cons_of_mem i hk)),
      hQ i List.mem_cons_self, Matrix.mulVec_mulVec]

/-- The matrix of the restricted original Hermitian form is Hermitian. -/
theorem isHermitian_matrix_of_original_form
    (J : (n → ℂ) →ₗ[ℂ] M) (c : InnerProductSpace.Core ℂ M)
    (hmetric : ∀ x y, c.inner (J x) (J y) = star x ⬝ᵥ y)
    (T : Module.End ℂ M) (A : Matrix n n ℂ)
    (hT : ∀ x, T (J x) = J (A *ᵥ x))
    (hH : ∀ x y, c.inner x (T y) = star (c.inner y (T x))) :
    A.IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i k
  have h := hH (J (Pi.single i 1)) (J (Pi.single k 1))
  rw [hT, hT, hmetric, hmetric] at h
  simpa using h.symm

/-- The nonnegativity in the admitted original form criterion passes
to the literal Cartan matrix under an isometric embedding. -/
theorem posSemidef_matrix_of_original_form
    (J : (n → ℂ) →ₗ[ℂ] M) (c : InnerProductSpace.Core ℂ M)
    (hmetric : ∀ x y, c.inner (J x) (J y) = star x ⬝ᵥ y)
    (T : Module.End ℂ M) (A : Matrix n n ℂ)
    (hT : ∀ x, T (J x) = J (A *ᵥ x))
    (hH : ∀ x y, c.inner x (T y) = star (c.inner y (T x)))
    (hpos : ∀ x, 0 ≤ c.inner x (T x)) :
    A.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_matrix_of_original_form J c hmetric T A hT hH)
  intro x
  have h := hpos (J x)
  rwa [hT, hmetric] at h

/-- Injectivity of the Cartan embedding identifies any two matrices
having the same original long-operator restriction. -/
theorem matrix_eq_of_original_restriction
    (J : (n → ℂ) →ₗ[ℂ] M) (hJ : Function.Injective J)
    (T : Module.End ℂ M) (A B : Matrix n n ℂ)
    (hA : ∀ x, T (J x) = J (A *ᵥ x))
    (hB : ∀ x, T (J x) = J (B *ᵥ x)) : A = B := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  exact hJ ((hA x).symm.trans (hB x))

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.matrix_list_operator_on_embedding
#print axioms Langlands.RealCoveringGroups.isHermitian_matrix_of_original_form
#print axioms Langlands.RealCoveringGroups.posSemidef_matrix_of_original_form

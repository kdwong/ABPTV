import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianPositivityConstantRank
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-! # Constant-rank deformation and a negative limiting direction

This draft proves the finite-dimensional obstruction used in spherical FPP.
It does not identify a matrix with an original principal-series intertwiner.
-/

noncomputable section

open Matrix Filter
open scoped ComplexOrder Topology

namespace Langlands.RealCoveringGroups

variable {n X : Type*} [Fintype n] [TopologicalSpace X] [PreconnectedSpace X]

/-- A negative limiting value contradicts positivity anywhere in a continuous
Hermitian family of constant rank on a preconnected space. -/
theorem not_posSemidef_of_negative_limit
    (A : X → Matrix n n ℂ) (hA : Continuous A)
    (hh : ∀ x, (A x).IsHermitian) (r : ℕ) (hr : ∀ x, (A x).rank = r)
    (x₀ : X) (f : ℕ → X) (v : n → ℂ) (a : ℝ) (ha : a < 0)
    (hlim : Tendsto (fun k ↦ (star v ⬝ᵥ (A (f k) *ᵥ v)).re) atTop (𝓝 a)) :
    ¬ (A x₀).PosSemidef := by
  intro hp
  have hpos (k : ℕ) : 0 ≤ (star v ⬝ᵥ (A (f k) *ᵥ v)).re :=
    (posSemidef_of_continuous_of_rank_eq A hA hh r hr hp (f k)).re_dotProduct_nonneg v
  exact (not_le_of_gt ha) (ge_of_tendsto hlim (Eventually.of_forall hpos))

/-- A nonzero vector tending to its negative under the family supplies
a strictly negative limiting value, including when the matrices are singular. -/
theorem not_posSemidef_of_tendsto_neg
    [DecidableEq n] (A : X → Matrix n n ℂ) (hA : Continuous A)
    (hh : ∀ x, (A x).IsHermitian) (r : ℕ) (hr : ∀ x, (A x).rank = r)
    (x₀ : X) (f : ℕ → X) (v : n → ℂ) (hv : v ≠ 0)
    (hlim : Tendsto (fun k ↦ A (f k) *ᵥ v) atTop (𝓝 (-v))) :
    ¬ (A x₀).PosSemidef := by
  have hnorm : 0 < (star v ⬝ᵥ v).re := by
    simpa using (Matrix.PosDef.one : (1 : Matrix n n ℂ).PosDef).re_dotProduct_pos hv
  apply not_posSemidef_of_negative_limit A hA hh r hr x₀ f v
    (-(star v ⬝ᵥ v).re) (neg_lt_zero.mpr hnorm)
  have hc : Continuous (fun w : n → ℂ ↦ (star v ⬝ᵥ w).re) :=
    Complex.continuous_re.comp (continuous_const.dotProduct continuous_id)
  simpa only [Function.comp_def, dotProduct_neg, Complex.neg_re] using
    (hc.tendsto (-v)).comp hlim

/-- Invertible factors outside a fixed Levi matrix preserve its rank. -/
theorem rank_mul_eq_of_isUnit [DecidableEq n]
    (B C : Matrix n n ℂ) (hB : IsUnit B) : (B * C).rank = C.rank :=
  Matrix.rank_mul_eq_right_of_isUnit_det B C (hB.map (Matrix.detMonoidHom : _ →* ℂ))

/-- The factorization into an invertible family and a fixed matrix
establishes the constant-rank hypothesis of the limiting obstruction. -/
theorem not_posSemidef_of_factorization_tendsto_neg [DecidableEq n]
    (A B : X → Matrix n n ℂ) (C : Matrix n n ℂ)
    (hA : Continuous A) (hh : ∀ x, (A x).IsHermitian)
    (hfactor : ∀ x, A x = B x * C) (hB : ∀ x, IsUnit (B x))
    (x₀ : X) (f : ℕ → X) (v : n → ℂ) (hv : v ≠ 0)
    (hCv : C *ᵥ v = v)
    (hlim : Tendsto (fun k ↦ B (f k) *ᵥ v) atTop (𝓝 (-v))) :
    ¬ (A x₀).PosSemidef := by
  apply not_posSemidef_of_tendsto_neg A hA hh C.rank
    (fun x ↦ by rw [hfactor x]; exact rank_mul_eq_of_isUnit _ _ (hB x)) x₀ f v hv
  simpa only [hfactor, ← Matrix.mulVec_mulVec, hCv] using hlim

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.not_posSemidef_of_negative_limit
#print axioms Langlands.RealCoveringGroups.not_posSemidef_of_tendsto_neg
#print axioms Langlands.RealCoveringGroups.not_posSemidef_of_factorization_tendsto_neg

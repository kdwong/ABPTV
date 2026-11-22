import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylOperators
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Invertibility and limits of normalized reflection factors

The factor is the existing normalizedWeylFactor. Matrices are its expression
in the coordinate basis, by LinearMap.toMatrix'. No new factor is defined.
-/

noncomputable section

open Matrix Filter
open scoped Topology

namespace Langlands.RealCoveringGroups

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "R[" S "," z "]" =>
  LinearMap.toMatrix' (normalizedWeylFactor (Matrix.toLin' S) z)

/-- Expression of the existing normalized factor in the coordinate basis. -/
theorem toMatrix_normalizedWeylFactor (S : Matrix n n ℂ) (z : ℂ) :
    R[S,z] = (1 + z)⁻¹ • (1 + z • S) := by
  simp [normalizedWeylFactor]

/-- An involution has no singular numerator away from z = 1 and z = -1. -/
theorem isUnit_one_add_smul_involution (S : Matrix n n ℂ) (hS : S * S = 1)
    (z : ℂ) (hz : 1 - z * z ≠ 0) : IsUnit (1 + z • S) := by
  apply IsUnit.of_mul_eq_one ((1 - z * z)⁻¹ • (1 - z • S))
  have hp : (1 + z • S) * (1 - z • S) = (1 - z * z) • (1 : Matrix n n ℂ) := by
    simp only [mul_sub, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hS]
    module
  rw [Matrix.mul_smul, hp, smul_smul, inv_mul_cancel₀ hz, one_smul]

/-- The normalized factor is invertible whenever z is neither 1 nor -1. -/
theorem isUnit_normalizedWeylFactor_matrix (S : Matrix n n ℂ) (hS : S * S = 1)
    (z : ℂ) (hplus : 1 + z ≠ 0) (hminus : 1 - z ≠ 0) : IsUnit R[S,z] := by
  rw [toMatrix_normalizedWeylFactor]
  have hz : 1 - z * z ≠ 0 := by
    have h : (1 + z) * (1 - z) ≠ 0 := mul_ne_zero hplus hminus
    convert h using 1
    ring
  rw [Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero hplus)).map (algebraMap ℂ _)).mul
    (isUnit_one_add_smul_involution S hS z hz)

/-- Outside a Levi the real parameters exceed one, so both exceptional
values are avoided, including at the initial parameter. -/
theorem isUnit_normalizedWeylFactor_matrix_of_one_lt
    (S : Matrix n n ℂ) (hS : S * S = 1) (z : ℝ) (hz : 1 < z) :
    IsUnit R[S,(z : ℂ)] := by
  apply isUnit_normalizedWeylFactor_matrix S hS
  · have h : 1 + z ≠ 0 := by linarith
    exact_mod_cast h
  · have h : 1 - z ≠ 0 := by linarith
    exact_mod_cast h

/-- A finite product of nonsingular outside-Levi factors is invertible. -/
theorem isUnit_prod_normalizedWeylFactor_matrix {ι : Type*}
    (l : List ι) (S : ι → Matrix n n ℂ) (z : ι → ℝ)
    (hS : ∀ i ∈ l, S i * S i = 1) (hz : ∀ i ∈ l, 1 < z i) :
    IsUnit (l.map (fun i ↦ R[S i,(z i : ℂ)])).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (isUnit_normalizedWeylFactor_matrix_of_one_lt (S i)
      (hS i List.mem_cons_self) (z i) (hz i List.mem_cons_self)).mul
      (ih (fun j hj ↦ hS j (List.mem_cons_of_mem i hj))
        (fun j hj ↦ hz j (List.mem_cons_of_mem i hj)))

/-- The factor equals its limiting reflection plus a term tending to zero. -/
theorem normalizedWeylFactor_matrix_eq_reflection_add
    (S : Matrix n n ℂ) (z : ℂ) (hz : 1 + z ≠ 0) :
    R[S,z] = S + (1 + z)⁻¹ • (1 - S) := by
  rw [toMatrix_normalizedWeylFactor]
  have hc : (1 + z)⁻¹ * z = 1 - (1 + z)⁻¹ := by field_simp; ring
  simp only [smul_add, smul_sub, smul_smul, hc]
  module

/-- If its real parameter tends to positive infinity, a normalized
reflection factor tends to the reflection. -/
theorem tendsto_normalizedWeylFactor_matrix
    (S : Matrix n n ℂ) (z : ℕ → ℝ) (hz : Tendsto z atTop atTop)
    (hplus : ∀ k, 1 + z k ≠ 0) :
    Tendsto (fun k ↦ R[S,(z k : ℂ)]) atTop (𝓝 S) := by
  have hinv : Tendsto (fun k ↦ (1 + z k)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 hz)
  have hc : Tendsto (fun k ↦ ((1 + (z k : ℂ))⁻¹)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_zero, Complex.ofReal_inv, Complex.ofReal_add,
      Complex.ofReal_one] using Complex.continuous_ofReal.continuousAt.tendsto.comp hinv
  have he (k : ℕ) : R[S,(z k : ℂ)] = S + (1 + (z k : ℂ))⁻¹ • (1 - S) :=
    normalizedWeylFactor_matrix_eq_reflection_add S _ (by exact_mod_cast hplus k)
  simp_rw [he]
  simpa using tendsto_const_nhds.add (hc.smul_const (1 - S))

/-- The limit of any prescribed finite product is the product of its
reflection limits, with precisely the original order of multiplication. -/
theorem tendsto_prod_normalizedWeylFactor_matrix {ι : Type*}
    (l : List ι) (S : ι → Matrix n n ℂ) (z : ι → ℕ → ℝ)
    (hz : ∀ i ∈ l, Tendsto (z i) atTop atTop)
    (hplus : ∀ i ∈ l, ∀ k, 1 + z i k ≠ 0) :
    Tendsto (fun k ↦ (l.map fun i ↦ R[S i,(z i k : ℂ)]).prod) atTop
      (𝓝 (l.map S).prod) := by
  apply tendsto_list_prod l
  intro i hi
  exact tendsto_normalizedWeylFactor_matrix (S i) (z i) (hz i hi) (hplus i hi)

/-- Every normalized factor fixes the fixed vectors of its reflection. -/
theorem normalizedWeylFactor_matrix_mulVec_eq_of_fixed
    (S : Matrix n n ℂ) (z : ℂ) (hz : 1 + z ≠ 0)
    (v : n → ℂ) (hv : S *ᵥ v = v) : R[S,z] *ᵥ v = v := by
  rw [toMatrix_normalizedWeylFactor, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, hv]
  calc
    (1 + z)⁻¹ • (v + z • v) = ((1 + z)⁻¹ * (1 + z)) • v := by
      rw [mul_smul, add_smul, one_smul]
    _ = v := by rw [inv_mul_cancel₀ hz, one_smul]

/-- A product fixes any vector fixed by every factor, in its given order. -/
theorem matrix_list_prod_mulVec_eq_of_fixed {ι : Type*}
    (l : List ι) (S : ι → Matrix n n ℂ) (v : n → ℂ)
    (hfix : ∀ i ∈ l, S i *ᵥ v = v) : (l.map S).prod *ᵥ v = v := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
    rw [ih (fun j hj ↦ hfix j (List.mem_cons_of_mem i hj)), hfix i List.mem_cons_self]

/-- The normalized Levi operator fixes every vector fixed by its simple
reflections, including at reducibility parameters in the Levi. -/
theorem prod_normalizedWeylFactor_matrix_mulVec_eq_of_fixed {ι : Type*}
    (l : List ι) (S : ι → Matrix n n ℂ) (z : ι → ℂ)
    (hz : ∀ i ∈ l, 1 + z i ≠ 0)
    (v : n → ℂ) (hv : ∀ i ∈ l, S i *ᵥ v = v) :
    (l.map (fun i ↦ R[S i,z i])).prod *ᵥ v = v :=
  matrix_list_prod_mulVec_eq_of_fixed l _ v (fun i hi ↦
    normalizedWeylFactor_matrix_mulVec_eq_of_fixed (S i) (z i) (hz i hi) v (hv i hi))

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.isUnit_normalizedWeylFactor_matrix
#print axioms Langlands.RealCoveringGroups.tendsto_prod_normalizedWeylFactor_matrix

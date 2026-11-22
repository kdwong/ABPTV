import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.Deformation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.Factors
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # The reflection-matrix obstruction in the spherical FPP argument

The matrices are factored in a prescribed order. The fixed right factor
is the Levi operator. The left factors have real parameters a + b t,
where a > 1 and b > 0. Their limiting reflection product reverses the
nonzero vector fixed by the Levi factor.
-/

noncomputable section

open Matrix Filter
open scoped Topology ComplexOrder NNReal

namespace Langlands.RealCoveringGroups

variable {n ι : Type*} [Fintype n] [DecidableEq n]

local notation "R[" S "," z "]" =>
  LinearMap.toMatrix' (normalizedWeylFactor (Matrix.toLin' S) z)

/-- The finite-dimensional FPP obstruction. All continuous and invertible
factor assertions are derived from the displayed rational expression.
Hermitian symmetry is the adjoint identity of Section 13 in applications. -/
theorem not_posSemidef_of_reflection_product
    (l : List ι) (S : ι → Matrix n n ℂ) (a b : ι → ℝ)
    (hS : ∀ i ∈ l, S i * S i = 1)
    (ha : ∀ i ∈ l, 1 < a i) (hb : ∀ i ∈ l, 0 < b i)
    (C : Matrix n n ℂ) (A : ℝ≥0 → Matrix n n ℂ)
    (hfactor : ∀ t, A t =
      (l.map (fun i ↦ R[S i,((a i + b i * (t : ℝ) : ℝ) : ℂ)])).prod * C)
    (hH : ∀ t, (A t).IsHermitian)
    (v : n → ℂ) (hv : v ≠ 0) (hCv : C *ᵥ v = v)
    (hop : (l.map S).prod *ᵥ v = -v) :
    ¬ (A 0).PosSemidef := by
  let B : ℝ≥0 → Matrix n n ℂ := fun t ↦
    (l.map (fun i ↦ R[S i,((a i + b i * (t : ℝ) : ℝ) : ℂ)])).prod
  have hz (i : ι) (hi : i ∈ l) (t : ℝ≥0) : 1 < a i + b i * (t : ℝ) := by
    nlinarith [ha i hi, hb i hi, t.coe_nonneg]
  have hd (i : ι) (hi : i ∈ l) (t : ℝ≥0) :
      1 + ((a i + b i * (t : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have h : 1 + (a i + b i * (t : ℝ)) ≠ 0 := by linarith [hz i hi t]
    exact_mod_cast h
  have hBcont : Continuous B := by
    apply continuous_list_prod l
    intro i hi
    simp_rw [toMatrix_normalizedWeylFactor]
    have hc : Continuous (fun t : ℝ≥0 ↦ ((a i + b i * (t : ℝ) : ℝ) : ℂ)) := by
      fun_prop
    exact ((continuous_const.add hc).inv₀ (hd i hi)).smul
      (continuous_const.add (hc.smul continuous_const))
  have hAcont : Continuous A := by
    have he : A = fun t ↦ B t * C := funext hfactor
    rw [he]
    exact hBcont.mul continuous_const
  have hBunit (t : ℝ≥0) : IsUnit (B t) :=
    isUnit_prod_normalizedWeylFactor_matrix l S
      (fun i ↦ a i + b i * (t : ℝ)) hS (fun i hi ↦ hz i hi t)
  have hgrowth (i : ι) (hi : i ∈ l) :
      Tendsto (fun k : ℕ ↦ a i + b i * (k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop (a i)
      (tendsto_natCast_atTop_atTop.const_mul_atTop (hb i hi))
  have hplusN (i : ι) (hi : i ∈ l) (k : ℕ) :
      1 + (a i + b i * (k : ℝ)) ≠ 0 := by
    have h : 1 < a i + b i * (k : ℝ) := by
      nlinarith [ha i hi, hb i hi, Nat.cast_nonneg (α := ℝ) k]
    linarith
  have hlimit : Tendsto (fun k : ℕ ↦ B (k : ℝ≥0)) atTop (𝓝 (l.map S).prod) := by
    simpa only [B, NNReal.coe_natCast] using tendsto_prod_normalizedWeylFactor_matrix l S
      (fun i k ↦ a i + b i * (k : ℝ)) hgrowth hplusN
  have hc : Continuous (fun D : Matrix n n ℂ ↦ D *ᵥ v) :=
    continuous_id.matrix_mulVec continuous_const
  have hvlimit : Tendsto (fun k : ℕ ↦ B (k : ℝ≥0) *ᵥ v) atTop (𝓝 (-v)) := by
    simpa only [Function.comp_def, hop] using (hc.tendsto _).comp hlimit
  exact not_posSemidef_of_factorization_tendsto_neg A B C hAcont hH hfactor hBunit
    0 (fun k : ℕ ↦ (k : ℝ≥0)) v hv hCv hvlimit

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.not_posSemidef_of_reflection_product

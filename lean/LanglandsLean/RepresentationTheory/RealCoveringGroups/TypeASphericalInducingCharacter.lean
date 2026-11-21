import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The split logarithm for spherical induction in type A -/

noncomputable section

open Matrix
open scoped BigOperators

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "M" => Matrix J J ℝ
local notation "GL" => Matrix.GeneralLinearGroup J ℝ

/-- The upper triangular subgroup of the real general linear group.

Blueprint: unitary_shimura.type_a_spherical_inducing_character
-/
def typeAUpperTriangularSubgroup (J : Type*) [Fintype J] [LinearOrder J] :
    Subgroup (Matrix.GeneralLinearGroup J ℝ) where
  carrier := {g | (g : Matrix J J ℝ).IsUpperTriangular}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' {a b} ha hb := Matrix.BlockTriangular.mul ha hb
  inv_mem' {a} ha := by
    change ((a⁻¹ : Matrix.GeneralLinearGroup J ℝ) : Matrix J J ℝ).IsUpperTriangular
    rw [Matrix.coe_units_inv]
    let : Invertible (a : Matrix J J ℝ) := Units.invertible a
    exact Matrix.blockTriangular_inv_of_blockTriangular ha

local notation "B" => typeAUpperTriangularSubgroup J

private theorem typeAUpperTriangular_diagonal_ne_zero (b : B) (i : J) :
    ((b.val : GL) : M) i i ≠ 0 := by
  have hb : ((b.val : GL) : M).IsUpperTriangular := b.property
  have hd := GeneralLinearGroup.det_ne_zero b.val
  rw [Matrix.det_of_isUpperTriangular hb] at hd
  exact (Finset.prod_ne_zero_iff.mp hd) i (Finset.mem_univ i)

private theorem typeAUpperTriangular_mul_diagonal (a b : B) (i : J) :
    (((a * b : B).val : GL) : M) i i =
      ((a.val : GL) : M) i i * ((b.val : GL) : M) i i := by
  change ∑ k : J, ((a.val : GL) : M) i k * ((b.val : GL) : M) k i = _
  apply Finset.sum_eq_single i
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hl | hg
    · rw [show ((a.val : GL) : M) i k = 0 from a.property hl, zero_mul]
    · rw [show ((b.val : GL) : M) k i = 0 from b.property hg, mul_zero]
  · simp

/-- The split logarithm is the coordinatewise real logarithm of the
absolute values of the diagonal entries.

Blueprint: unitary_shimura.type_a_spherical_inducing_character
-/
def typeAUpperTriangularLog : B →* Multiplicative (J → ℝ) where
  toFun b := Multiplicative.ofAdd (fun i ↦ Real.log (((b.val : GL) : M) i i))
  map_one' := by
    change Multiplicative.ofAdd (fun i ↦ Real.log ((1 : M) i i)) = Multiplicative.ofAdd 0
    congr 1
    funext i
    simp
  map_mul' a b := by
    apply congrArg Multiplicative.ofAdd
    funext i
    change Real.log ((((a * b : B).val : GL) : M) i i) =
      Real.log (((a.val : GL) : M) i i) + Real.log (((b.val : GL) : M) i i)
    rw [typeAUpperTriangular_mul_diagonal,
      Real.log_mul (typeAUpperTriangular_diagonal_ne_zero a i)
        (typeAUpperTriangular_diagonal_ne_zero b i)]

/-- The sum of the Cartan logarithm coordinates is the logarithm of
the absolute value of the determinant.

Blueprint: unitary_shimura.type_a_spherical_inducing_character
-/
theorem typeAUpperTriangularLog_sum (b : B) :
    ∑ i : J, (typeAUpperTriangularLog b).toAdd i = Real.log ((b.val : GL) : M).det := by
  have hb : ((b.val : GL) : M).IsUpperTriangular := b.property
  rw [Matrix.det_of_isUpperTriangular hb,
    Real.log_prod (fun i _ ↦ typeAUpperTriangular_diagonal_ne_zero b i)]
  rfl

/-- Equal absolute values of the diagonal entries give a constant
split logarithm.

Blueprint: unitary_shimura.type_a_spherical_inducing_character
-/
theorem typeAUpperTriangularLog_eq_const_of_diag_abs (b : B) (c : ℝ)
    (h : ∀ i, |((b.val : GL) : M) i i| = c) :
    (typeAUpperTriangularLog b).toAdd = Real.log c • (1 : J → ℝ) := by
  funext i
  change Real.log (((b.val : GL) : M) i i) = Real.log c * 1
  rw [mul_one, ← h i, Real.log_abs]

/-- A spherical parameter trivial on scalar matrices and a normalization
by roots trivial on scalar matrices give trivial inducing action on
all upper triangular matrices with equal absolute diagonal values.

Blueprint: unitary_shimura.type_a_spherical_inducing_character
-/
theorem normalizedInducingRepresentation_typeA_eq_one_of_diag_abs
    (ν : (J → ℝ) →ₗ[ℝ] ℂ) (hν : ν 1 = 0)
    (roots : Finset ((J → ℝ) →ₗ[ℝ] ℝ)) (hroots : ∀ a ∈ roots, a 1 = 0)
    (b : B) (c : ℝ) (h : ∀ i, |((b.val : GL) : M) i i| = c) :
    normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
      (Representation.trivial ℂ Unit ℂ) roots ν b = 1 := by
  have hsum : (∑ a ∈ roots, a) (1 : J → ℝ) = 0 := by
    rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero hroots
  have harg : (ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ a ∈ roots, a))
      (typeAUpperTriangularLog b).toAdd = 0 := by
    rw [typeAUpperTriangularLog_eq_const_of_diag_abs b c h, map_smul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, hν, hsum,
      map_zero, smul_zero, add_zero]
  change Complex.exp ((ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ a ∈ roots, a))
      (typeAUpperTriangularLog b).toAdd) • (1 : Module.End ℂ ℂ) = 1
  rw [harg, Complex.exp_zero, one_smul]

/-- The sum of the split Cartan coordinates.

Blueprint: unitary_shimura.type_a_spherical_inducing_character
-/
def typeASplitCartanSum : (J → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : J, LinearMap.proj i

omit [LinearOrder J] in
private theorem typeASplitCartanSum_one :
    (typeASplitCartanSum (J := J)) 1 = (Fintype.card J : ℝ) := by
  simp [typeASplitCartanSum, LinearMap.sum_apply]

/-- Subtracting the mean gives the projection to the trace-zero
diagonal coordinates.

Blueprint: unitary_shimura.type_a_spherical_inducing_character
-/
def typeASplitCartanProjection [Nonempty J] :
    (J → ℝ) →ₗ[ℝ] (typeASplitCartanSum (J := J)).ker :=
  (LinearMap.id - ((Fintype.card J : ℝ)⁻¹ • typeASplitCartanSum).smulRight 1).codRestrict _
    (fun a ↦ by
      have hn : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      change typeASplitCartanSum (a - ((Fintype.card J : ℝ)⁻¹ * typeASplitCartanSum a) • 1) = 0
      rw [map_sub, map_smul, typeASplitCartanSum_one, smul_eq_mul]
      rw [mul_assoc, mul_comm (typeASplitCartanSum a), ← mul_assoc,
        inv_mul_cancel₀ hn, one_mul, sub_self])

/-- The Cartan logarithm of a triangular matrix of determinant one
belongs to the special linear split Cartan.

Blueprint: unitary_shimura.type_a_spherical_inducing_character
-/
theorem typeAUpperTriangularLog_mem_splitCartanSum_ker (b : B)
    (hd : ((b.val : GL) : M).det = 1) :
    (typeAUpperTriangularLog b).toAdd ∈ (typeASplitCartanSum (J := J)).ker := by
  rw [LinearMap.mem_ker]
  simp only [typeASplitCartanSum, LinearMap.sum_apply, LinearMap.proj_apply,
    typeAUpperTriangularLog_sum, hd, Real.log_one]

omit [LinearOrder J] in
/-- Every parameter of the special linear split Cartan has a unique
extension to the general linear split Cartan vanishing on scalars.

Blueprint: unitary_shimura.type_a_spherical_inducing_character
-/
theorem existsUnique_typeACentralTrivialParameter [Nonempty J]
    (ν : (typeASplitCartanSum (J := J)).ker →ₗ[ℝ] ℂ) :
    ∃! f : (J → ℝ) →ₗ[ℝ] ℂ, f 1 = 0 ∧
      ∀ a : (typeASplitCartanSum (J := J)).ker, f (a : J → ℝ) = ν a := by
  let E := typeASplitCartanProjection (J := J)
  have hn : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : E 1 = 0 := by
    apply Subtype.ext
    change (1 : J → ℝ) -
      ((Fintype.card J : ℝ)⁻¹ * typeASplitCartanSum 1) • 1 = 0
    rw [typeASplitCartanSum_one, inv_mul_cancel₀ hn, one_smul, sub_self]
  refine ⟨ν.comp E, ⟨by simp only [LinearMap.comp_apply, h1, map_zero], ?_⟩, ?_⟩
  · intro a
    apply congrArg ν
    apply Subtype.ext
    have ha := LinearMap.mem_ker.mp a.property
    change (a : J → ℝ) -
      ((Fintype.card J : ℝ)⁻¹ * typeASplitCartanSum a.val) • 1 = a.val
    rw [ha, mul_zero, zero_smul, sub_zero]
  · intro f hf
    apply LinearMap.ext
    intro a
    have he := hf.2 (E a)
    change f (a - ((Fintype.card J : ℝ)⁻¹ * typeASplitCartanSum a) • 1) = ν (E a) at he
    rw [map_sub, map_smul, hf.1, smul_zero, sub_zero] at he
    exact he

end Langlands.RealCoveringGroups

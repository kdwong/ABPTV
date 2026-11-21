import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.QuadraticReflectionFactorization
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup

/-! # Orthogonal reflections from Clifford units -/

noncomputable section

open CliffordAlgebra QuadraticMap

namespace Langlands.ClassicalAndExceptionalGroups

section Field

variable {k : Type*} [Field k] [CharZero k] {M : Type*} [AddCommGroup M] [Module k M]

local instance spinReflectionTwoInvertible : Invertible (2 : k) :=
  invertibleOfNonzero (by norm_num)

variable (Q : QuadraticForm k M)

private theorem ι_quadraticReflection_mul_ι (x : M) (hx : Q x ≠ 0) (v : M) :
    ι Q (quadraticReflectionOverField Q x hx v) * ι Q x = involute (ι Q x) * ι Q v := by
  have hp : 2 * associated (R := k) Q x v = polar Q x v := by
    have h := congrArg (fun L : LinearMap.BilinForm k M ↦ L x v) (two_nsmul_associated k Q)
    simpa only [two_nsmul, LinearMap.add_apply, two_mul, polarBilin_apply_apply] using h
  have hcoef : (2 / Q x * associated (R := k) Q x v) * Q x = polar Q x v := by
    rw [← hp]
    field_simp
  rw [quadraticReflectionOverField_apply, map_sub, map_smul, sub_mul, smul_mul_assoc,
    ι_sq_scalar, Algebra.smul_def, ← map_mul (algebraMap k (CliffordAlgebra Q)),
    hcoef, ← ι_mul_ι_add_swap, involute_ι, neg_mul]
  abel

private theorem exists_lipschitzGroup_implements_reflection (x : M) (hx : Q x ≠ 0) :
    ∃ u ∈ lipschitzGroup Q, ∀ v,
      ι Q (quadraticReflectionOverField Q x hx v) * (u : CliffordAlgebra Q) =
        involute (u : CliffordAlgebra Q) * ι Q v := by
  let : Invertible (Q x) := invertibleOfNonzero hx
  let : Invertible (ι Q x) := invertibleιOfInvertible Q x
  let u := unitOfInvertible (ι Q x)
  exact ⟨u, Subgroup.subset_closure ⟨x, rfl⟩, ι_quadraticReflection_mul_ι Q x hx⟩

/-- Every isometry of the original nondegenerate finite-dimensional quadratic
space is given by twisted conjugation by a Lipschitz unit.

Blueprint: classical_and_exceptional_groups.spin_reflection_action
-/
theorem exists_lipschitzGroup_implements_isometry_over_field [FiniteDimensional k M]
    (hQ : Q.Nondegenerate) (f : M ≃ₗ[k] M) (hf : ∀ v, Q (f v) = Q v) :
    ∃ u ∈ lipschitzGroup Q, ∀ v,
      ι Q (f v) * (u : CliffordAlgebra Q) = involute (u : CliffordAlgebra Q) * ι Q v := by
  have hf' := mem_closure_quadraticReflections_over_field Q hQ f hf
  clear hf
  induction hf' using Subgroup.closure_induction'' with
  | mem g hg =>
    obtain ⟨x, hx, rfl⟩ := hg
    exact exists_lipschitzGroup_implements_reflection Q x hx
  | inv_mem g hg =>
    obtain ⟨x, hx, rfl⟩ := hg
    rw [quadraticReflectionOverField, Module.reflection_inv]
    exact exists_lipschitzGroup_implements_reflection Q x hx
  | one =>
    exact ⟨1, (lipschitzGroup Q).one_mem, fun v ↦ by simp⟩
  | mul g h _ _ hg hh =>
    obtain ⟨u, hu, hu'⟩ := hg
    obtain ⟨w, hw, hw'⟩ := hh
    refine ⟨u * w, (lipschitzGroup Q).mul_mem hu hw, fun v ↦ ?_⟩
    change ι Q (g (h v)) * ((u : CliffordAlgebra Q) * (w : CliffordAlgebra Q)) =
      involute ((u : CliffordAlgebra Q) * (w : CliffordAlgebra Q)) * ι Q v
    rw [← mul_assoc, hu', mul_assoc, hw', map_mul, mul_assoc]


end Field

/-- Every isometry of the original nondegenerate finite-dimensional quadratic
space is given by twisted conjugation by a Lipschitz unit.

Blueprint: classical_and_exceptional_groups.spin_reflection_action
-/
theorem exists_lipschitzGroup_implements_isometry
    {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (Q : QuadraticForm ℝ M) (hQ : Q.Nondegenerate) (f : M ≃ₗ[ℝ] M) (hf : ∀ v, Q (f v) = Q v) :
    ∃ u ∈ lipschitzGroup Q, ∀ v,
      ι Q (f v) * (u : CliffordAlgebra Q) = involute (u : CliffordAlgebra Q) * ι Q v :=
  exists_lipschitzGroup_implements_isometry_over_field Q hQ f hf

end Langlands.ClassicalAndExceptionalGroups

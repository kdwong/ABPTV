import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanInvolution
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Module

/-!
# Eigenspaces of a real Lie algebra involution

The home node is `unitary_shimura.cartan_decomposition`, in
`RepresentationTheory.RealCoveringGroups`. The two vector subspaces are the
existing eigenspaces at 1 and -1. Only the fixed space is a Lie subalgebra.
The direct sum and bracket relations require no positivity hypothesis.
The Killing-form signs use the existing Cartan-involution predicate.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The fixed vectors of a Lie automorphism, as a Lie subalgebra with
underlying submodule equal to its 1-eigenspace.

Blueprint: unitary_shimura.cartan_decomposition
-/
def fixedLieSubalgebra (ϑ : L ≃ₗ⁅ℝ⁆ L) : LieSubalgebra ℝ L where
  toSubmodule := Module.End.eigenspace ϑ.toLinearMap 1
  lie_mem' := by
    intro x y hx hy
    change x ∈ Module.End.eigenspace ϑ.toLinearMap 1 at hx
    change y ∈ Module.End.eigenspace ϑ.toLinearMap 1 at hy
    change ⁅x, y⁆ ∈ Module.End.eigenspace ϑ.toLinearMap 1
    rw [Module.End.mem_eigenspace_iff] at hx hy ⊢
    simp only [one_smul] at hx hy ⊢
    change ϑ x = x at hx
    change ϑ y = y at hy
    change ϑ ⁅x, y⁆ = ⁅x, y⁆
    rw [ϑ.map_lie, hx, hy]

/-- Membership in the fixed Lie subalgebra is the literal fixed-vector equation.

Blueprint: unitary_shimura.cartan_decomposition
-/
@[simp] theorem mem_fixedLieSubalgebra (ϑ : L ≃ₗ⁅ℝ⁆ L) (x : L) :
    x ∈ fixedLieSubalgebra ϑ ↔ ϑ x = x := by
  change x ∈ Module.End.eigenspace ϑ.toLinearMap 1 ↔ _
  rw [Module.End.mem_eigenspace_iff]
  simp only [one_smul]
  rfl

/-- The fixed component of a vector belongs to the 1-eigenspace.

Blueprint: unitary_shimura.cartan_decomposition
-/
theorem half_add_mem_eigenspace (ϑ : L ≃ₗ⁅ℝ⁆ L)
    (hϑ : Function.Involutive ϑ) (x : L) :
    (2⁻¹ : ℝ) • (x + ϑ x) ∈ Module.End.eigenspace ϑ.toLinearMap 1 := by
  rw [Module.End.mem_eigenspace_iff]
  change ϑ ((2⁻¹ : ℝ) • (x + ϑ x)) = _
  simp only [map_smul, map_add, one_smul]
  rw [hϑ, add_comm]

/-- The other component belongs to the -1-eigenspace.

Blueprint: unitary_shimura.cartan_decomposition
-/
theorem half_sub_mem_eigenspace (ϑ : L ≃ₗ⁅ℝ⁆ L)
    (hϑ : Function.Involutive ϑ) (x : L) :
    (2⁻¹ : ℝ) • (x - ϑ x) ∈ Module.End.eigenspace ϑ.toLinearMap (-1) := by
  rw [Module.End.mem_eigenspace_iff]
  change ϑ ((2⁻¹ : ℝ) • (x - ϑ x)) = _
  simp only [map_smul, map_sub, neg_one_smul]
  change (2⁻¹ : ℝ) • (ϑ x - ϑ (ϑ x)) = -((2⁻¹ : ℝ) • (x - ϑ x))
  rw [hϑ]
  module

/-- The explicit fixed and anti-fixed components sum to the original vector.

Blueprint: unitary_shimura.cartan_decomposition
-/
theorem half_add_add_half_sub (ϑ : L ≃ₗ⁅ℝ⁆ L) (x : L) :
    (2⁻¹ : ℝ) • (x + ϑ x) + (2⁻¹ : ℝ) • (x - ϑ x) = x := by
  module

/-- The two eigenspaces of an involutive real Lie automorphism are complementary.

Blueprint: unitary_shimura.cartan_decomposition
-/
theorem involution_eigenspaces_isCompl (ϑ : L ≃ₗ⁅ℝ⁆ L)
    (hϑ : Function.Involutive ϑ) :
    IsCompl (Module.End.eigenspace ϑ.toLinearMap 1)
      (Module.End.eigenspace ϑ.toLinearMap (-1)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hy
    rw [Module.End.mem_eigenspace_iff] at hx hy
    simp only [one_smul, neg_one_smul] at hx hy
    change ϑ x = x at hx
    change ϑ x = -x at hy
    have h : (2 : ℝ) • x = 0 := by
      calc
        (2 : ℝ) • x = x + x := two_smul ℝ x
        _ = x + -x := congrArg (fun y : L ↦ x + y) (hx.symm.trans hy)
        _ = 0 := add_neg_cancel x
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    exact Submodule.mem_sup.mpr ⟨_, half_add_mem_eigenspace ϑ hϑ x,
      _, half_sub_mem_eigenspace ϑ hϑ x, half_add_add_half_sub ϑ x⟩

/-- Every vector has a unique expression as a sum of fixed and anti-fixed vectors.

Blueprint: unitary_shimura.cartan_decomposition
-/
theorem existsUnique_eigenspace_add (ϑ : L ≃ₗ⁅ℝ⁆ L)
    (hϑ : Function.Involutive ϑ) (x : L) :
    ∃! u : Module.End.eigenspace ϑ.toLinearMap 1 ×
        Module.End.eigenspace ϑ.toLinearMap (-1),
      (u.1 : L) + u.2 = x :=
  Submodule.existsUnique_add_of_isCompl_prod (involution_eigenspaces_isCompl ϑ hϑ) x

/-- The bracket of two fixed vectors is fixed.

Blueprint: unitary_shimura.cartan_decomposition
-/
theorem lie_mem_fixed_fixed (ϑ : L ≃ₗ⁅ℝ⁆ L) {x y : L}
    (hx : x ∈ Module.End.eigenspace ϑ.toLinearMap 1)
    (hy : y ∈ Module.End.eigenspace ϑ.toLinearMap 1) :
    ⁅x, y⁆ ∈ Module.End.eigenspace ϑ.toLinearMap 1 :=
  (fixedLieSubalgebra ϑ).lie_mem hx hy

/-- The bracket of a fixed vector and an anti-fixed vector is anti-fixed.

Blueprint: unitary_shimura.cartan_decomposition
-/
theorem lie_mem_fixed_antifixed (ϑ : L ≃ₗ⁅ℝ⁆ L) {x y : L}
    (hx : x ∈ Module.End.eigenspace ϑ.toLinearMap 1)
    (hy : y ∈ Module.End.eigenspace ϑ.toLinearMap (-1)) :
    ⁅x, y⁆ ∈ Module.End.eigenspace ϑ.toLinearMap (-1) := by
  simp only [Module.End.mem_eigenspace_iff, one_smul, neg_one_smul] at hx hy ⊢
  change ϑ x = x at hx
  change ϑ y = -y at hy
  change ϑ ⁅x, y⁆ = -⁅x, y⁆
  rw [ϑ.map_lie, hx, hy, lie_neg]

/-- The bracket of two anti-fixed vectors is fixed.

Blueprint: unitary_shimura.cartan_decomposition
-/
theorem lie_mem_antifixed_antifixed (ϑ : L ≃ₗ⁅ℝ⁆ L) {x y : L}
    (hx : x ∈ Module.End.eigenspace ϑ.toLinearMap (-1))
    (hy : y ∈ Module.End.eigenspace ϑ.toLinearMap (-1)) :
    ⁅x, y⁆ ∈ Module.End.eigenspace ϑ.toLinearMap 1 := by
  simp only [Module.End.mem_eigenspace_iff, one_smul, neg_one_smul] at hx hy ⊢
  change ϑ x = -x at hx
  change ϑ y = -y at hy
  change ϑ ⁅x, y⁆ = ⁅x, y⁆
  rw [ϑ.map_lie, hx, hy, neg_lie, lie_neg, neg_neg]

/-- A real Lie subalgebra contained in the negative eigenspace of an automorphism
has zero bracket.

Blueprint: unitary_shimura.cartan_decomposition
-/
theorem lie_eq_zero_of_antifixed_subalgebra (a : LieSubalgebra ℝ L)
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ x : a, ϑ (x : L) = -(x : L)) (x y : a) :
    ⁅(x : L), (y : L)⁆ = 0 := by
  have negMem (z : a) : (z : L) ∈ Module.End.eigenspace ϑ.toLinearMap (-1) := by
    rw [Module.End.mem_eigenspace_iff, neg_one_smul]
    change ϑ (z : L) = -(z : L)
    exact ha z
  have hfix : ϑ ⁅(x : L), (y : L)⁆ = ⁅(x : L), (y : L)⁆ :=
    (mem_fixedLieSubalgebra ϑ _).mp (lie_mem_antifixed_antifixed ϑ (negMem x) (negMem y))
  have hneg := ha ⟨⁅(x : L), (y : L)⁆, a.lie_mem x.property y.property⟩
  have htwo : (2 : ℝ) • ⁅(x : L), (y : L)⁆ = 0 := by
    simpa only [two_smul, neg_add_cancel] using
      congrArg (fun z : L ↦ z + ⁅(x : L), (y : L)⁆) (hfix.symm.trans hneg)
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- Fixed and anti-fixed vectors are orthogonal for the Killing form.

Blueprint: unitary_shimura.cartan_decomposition
-/
theorem killingForm_fixed_antifixed [FiniteDimensional ℝ L]
    (ϑ : L ≃ₗ⁅ℝ⁆ L) {x y : L}
    (hx : x ∈ Module.End.eigenspace ϑ.toLinearMap 1)
    (hy : y ∈ Module.End.eigenspace ϑ.toLinearMap (-1)) :
    killingForm ℝ L x y = 0 := by
  simp only [Module.End.mem_eigenspace_iff, one_smul, neg_one_smul] at hx hy
  change ϑ x = x at hx
  change ϑ y = -y at hy
  have h := LieAlgebra.killingForm_of_equiv_apply ϑ x y
  change killingForm ℝ L (ϑ x) (ϑ y) = _ at h
  rw [hx, hy, map_neg] at h
  linarith

/-- For a Cartan involution, the Killing form is negative on nonzero fixed vectors.

Blueprint: unitary_shimura.cartan_decomposition
-/
theorem IsCartanInvolution.killingForm_neg [FiniteDimensional ℝ L]
    [LieAlgebra.IsSemisimple ℝ L] {ϑ : L ≃ₗ⁅ℝ⁆ L}
    (hϑ : IsCartanInvolution ϑ) {x : L}
    (hx : x ∈ Module.End.eigenspace ϑ.toLinearMap 1) (hx0 : x ≠ 0) :
    killingForm ℝ L x x < 0 := by
  have h := hϑ.2 x hx0
  simp only [Module.End.mem_eigenspace_iff, one_smul] at hx
  change ϑ x = x at hx
  change -killingForm ℝ L x (ϑ x) > 0 at h
  rw [hx] at h
  linarith

/-- For a Cartan involution, the Killing form is positive on nonzero anti-fixed vectors.

Blueprint: unitary_shimura.cartan_decomposition
-/
theorem IsCartanInvolution.killingForm_pos [FiniteDimensional ℝ L]
    [LieAlgebra.IsSemisimple ℝ L] {ϑ : L ≃ₗ⁅ℝ⁆ L}
    (hϑ : IsCartanInvolution ϑ) {x : L}
    (hx : x ∈ Module.End.eigenspace ϑ.toLinearMap (-1)) (hx0 : x ≠ 0) :
    0 < killingForm ℝ L x x := by
  have h := hϑ.2 x hx0
  simp only [Module.End.mem_eigenspace_iff, neg_one_smul] at hx
  change ϑ x = -x at hx
  change -killingForm ℝ L x (ϑ x) > 0 at h
  simpa only [hx, map_neg, neg_neg] using h

end Langlands.RealCoveringGroups

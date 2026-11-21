import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGeneralLinearOrthogonal
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # Orthogonal subgroups of two coordinate blocks -/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℝ
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J

private def orthogonalMatrixToSubgroup (g : Matrix.orthogonalGroup J ℝ) : K :=
  ⟨typeAOrthogonalToGeneralLinear J g, ⟨g, rfl⟩⟩

/-- The orthogonal matrix having the specified coordinate signs.

Blueprint: unitary_shimura.type_a_orthogonal_block_subgroup
-/
def typeAOrthogonalSigns (d : J → ℤˣ) : K :=
  orthogonalMatrixToSubgroup
    ⟨Matrix.diagonal (fun i ↦ ((d i : ℤ) : ℝ)), by
      apply (Matrix.mem_orthogonalGroup_iff J ℝ).mpr
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
      funext i
      rcases Int.units_eq_one_or (d i) with h | h <;> norm_num [h]⟩

/-- The orthogonal matrix taking the (j)th coordinate vector to the
(\sigma(j))th coordinate vector.

Blueprint: unitary_shimura.type_a_orthogonal_block_subgroup
-/
def typeAOrthogonalPermutation (σ : Equiv.Perm J) : K :=
  orthogonalMatrixToSubgroup
    ⟨(σ⁻¹).permMatrix ℝ, by
      apply (Matrix.mem_orthogonalGroup_iff J ℝ).mpr
      rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_inv, mul_inv_cancel,
        Matrix.permMatrix_one]⟩

/-- The entries of the orthogonal permutation matrix.

Blueprint: unitary_shimura.type_a_orthogonal_block_subgroup
-/
theorem typeAOrthogonalPermutation_entry (σ : Equiv.Perm J) (i j : J) :
    ((typeAOrthogonalPermutation σ).val.val : M) i j = if i = σ j then 1 else 0 := by
  change (if j ∈ (σ⁻¹).toPEquiv i then (1 : ℝ) else 0) = _
  have he : j ∈ (σ⁻¹).toPEquiv i ↔ i = σ j := by
    simp only [Equiv.toPEquiv_apply, Option.mem_some, Equiv.Perm.inv_def]
    refine ⟨fun h ↦ (σ.apply_symm_apply i).symm.trans (congrArg σ h), ?_⟩
    intro h
    rw [h, σ.symm_apply_apply]
  exact if_congr he rfl rfl

private def typeABlockSigns (A : Finset J) (i : J) : ℤˣ :=
  if i ∈ A then -1 else 1

/-- The orthogonal subgroup centralizing the diagonal sign matrix of
the chosen coordinate subset.

Blueprint: unitary_shimura.type_a_orthogonal_block_subgroup
-/
def typeAOrthogonalBlockSubgroup (A : Finset J) : Subgroup K :=
  Subgroup.centralizer {typeAOrthogonalSigns (typeABlockSigns A)}

/-- Membership in the coordinate-block subgroup is equivalent to the
vanishing of all entries between distinct blocks.

Blueprint: unitary_shimura.type_a_orthogonal_block_subgroup
-/
theorem mem_typeAOrthogonalBlockSubgroup_iff (A : Finset J) (g : K) :
    g ∈ typeAOrthogonalBlockSubgroup A ↔
      ∀ i j : J, ¬ (i ∈ A ↔ j ∈ A) → (g.val.val : M) i j = 0 := by
  let s (i : J) : ℝ := ((typeABlockSigns A i : ℤ) : ℝ)
  simp only [typeAOrthogonalBlockSubgroup, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff,
    forall_eq]
  constructor
  · intro h i j hij
    have he := congrArg (fun u : K ↦ (u.val.val : M) i j) h
    change (Matrix.diagonal s * g.val.val) i j = (g.val.val * Matrix.diagonal s) i j at he
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · exact (hij (iff_of_true hi hj)).elim
    · simp [s, typeABlockSigns, hi, hj] at he
      linarith
    · simp [s, typeABlockSigns, hi, hj] at he
      linarith
    · exact (hij (iff_of_false hi hj)).elim
  · intro h
    apply Subtype.ext
    apply Units.ext
    ext i j
    change (Matrix.diagonal s * g.val.val) i j = (g.val.val * Matrix.diagonal s) i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simp [s, typeABlockSigns, hi, hj]
    · rw [h i j (fun hp ↦ hj (hp.mp hi)), zero_mul, mul_zero]
    · rw [h i j (fun hp ↦ hi (hp.mpr hj)), zero_mul, mul_zero]
    · simp [s, typeABlockSigns, hi, hj]

/-- All diagonal sign matrices preserve the coordinate blocks.

Blueprint: unitary_shimura.type_a_orthogonal_block_subgroup
-/
theorem typeAOrthogonalSigns_mem_block (A : Finset J) (d : J → ℤˣ) :
    typeAOrthogonalSigns d ∈ typeAOrthogonalBlockSubgroup A := by
  apply (mem_typeAOrthogonalBlockSubgroup_iff _ _).mpr
  intro i j hij
  have hne : i ≠ j := fun h ↦ hij (by rw [h])
  exact Matrix.diagonal_apply_ne _ hne

/-- Permutations preserving the coordinate subset give matrices in the
coordinate-block subgroup.

Blueprint: unitary_shimura.type_a_orthogonal_block_subgroup
-/
theorem typeAOrthogonalPermutation_mem_block (A : Finset J) (σ : Equiv.Perm J)
    (hσ : ∀ i, σ i ∈ A ↔ i ∈ A) :
    typeAOrthogonalPermutation σ ∈ typeAOrthogonalBlockSubgroup A := by
  apply (mem_typeAOrthogonalBlockSubgroup_iff _ _).mpr
  intro i j hij
  have hne : i ≠ σ j := fun h ↦ hij (by rw [h]; exact hσ j)
  rw [typeAOrthogonalPermutation_entry, if_neg hne]

end Langlands.RealCoveringGroups

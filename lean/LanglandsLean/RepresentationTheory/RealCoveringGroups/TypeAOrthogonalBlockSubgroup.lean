import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGeneralLinearOrthogonal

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

end Langlands.RealCoveringGroups

import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Tactic.Linarith

/-!
# The diagonal Cartan in the split odd orthogonal matrix algebra

Use the hyperbolic coordinates of `LieAlgebra.Orthogonal.JB`. The two
coordinates of each hyperbolic pair are interchanged by the involution on
indices, and the distinguished orthogonal coordinate is fixed.
-/

noncomputable section

open Matrix LieAlgebra.Orthogonal
open scoped Matrix

namespace Langlands.ClassicalAndExceptionalGroups

variable {ι : Type*}

local notation "J" => Unit ⊕ (ι ⊕ ι)
local notation "Mat" => Matrix J J ℝ

/-- Interchange the two coordinates of each hyperbolic pair. -/
def typeBMatrixOpposite : J → J
  | .inl u => .inl u
  | .inr (.inl i) => .inr (.inr i)
  | .inr (.inr i) => .inr (.inl i)

theorem typeBMatrixOpposite_involutive : Function.Involutive (typeBMatrixOpposite (ι := ι)) := by
  rintro (u | i | i) <;> rfl

@[simp] theorem typeBMatrixOpposite_opposite (i : J) :
    typeBMatrixOpposite (typeBMatrixOpposite i) = i := typeBMatrixOpposite_involutive i

/-- The value of the defining form on a coordinate and its opposite. -/
def typeBMatrixWeight : J → ℝ
  | .inl _ => 2
  | .inr _ => 1

theorem typeBMatrixWeight_ne_zero (i : J) : typeBMatrixWeight i ≠ 0 := by
  cases i <;> norm_num [typeBMatrixWeight]

@[simp] theorem typeBMatrixWeight_opposite (i : J) :
    typeBMatrixWeight (typeBMatrixOpposite i) = typeBMatrixWeight i := by
  rcases i with u | i | i <;> rfl

variable [DecidableEq ι]

/-- Entrywise expression for the standard split odd orthogonal form.

Blueprint: classical_and_exceptional_groups.type_b_matrix_cartan
-/
theorem typeB_JB_entry (i j : J) :
    JB ι ℝ i j = if typeBMatrixOpposite i = j then typeBMatrixWeight i else 0 := by
  rcases i with u | i | i <;> rcases j with v | j | j <;>
    simp [JB, JD, typeBMatrixOpposite, typeBMatrixWeight, Matrix.one_apply]

variable [Fintype ι]

attribute [local instance] LieRing.ofAssociativeRing

private theorem typeB_JB_mul_entry (X : Mat) (i j : J) :
    (JB ι ℝ * X) i j = typeBMatrixWeight i * X (typeBMatrixOpposite i) j := by
  simp only [Matrix.mul_apply, typeB_JB_entry, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

private theorem typeB_mul_JB_entry (X : Mat) (i j : J) :
    (X * JB ι ℝ) i j = X i (typeBMatrixOpposite j) * typeBMatrixWeight j := by
  have h (k : J) : typeBMatrixOpposite k = j ↔ k = typeBMatrixOpposite j := by
    constructor
    · intro he
      simpa only [typeBMatrixOpposite_opposite] using congrArg typeBMatrixOpposite he
    · intro he
      rw [he, typeBMatrixOpposite_opposite]
  simp only [Matrix.mul_apply, typeB_JB_entry, mul_ite, mul_zero, h, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, typeBMatrixWeight_opposite]

/-- The skew-adjoint equations in the standard hyperbolic coordinates.

Blueprint: classical_and_exceptional_groups.type_b_matrix_cartan
-/
theorem mem_typeB_iff_opposite_entries (X : Mat) : X ∈ typeB ι ℝ ↔
    ∀ i j : J, X (typeBMatrixOpposite j) (typeBMatrixOpposite i) * typeBMatrixWeight j =
      -(typeBMatrixWeight i * X i j) := by
  change X ∈ skewAdjointMatricesLieSubalgebra (JB ι ℝ) ↔ _
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change Xᵀ * JB ι ℝ = JB ι ℝ * (-X) ↔ _
  constructor
  · intro h i j
    have he := congrArg (fun A : Mat ↦ A (typeBMatrixOpposite i) j) h
    simpa only [typeB_mul_JB_entry, typeB_JB_mul_entry, Matrix.transpose_apply, Matrix.neg_apply,
      typeBMatrixOpposite_opposite, typeBMatrixWeight_opposite, mul_neg] using he
  · intro h
    ext i j
    simpa only [typeB_mul_JB_entry, typeB_JB_mul_entry, Matrix.transpose_apply, Matrix.neg_apply,
      typeBMatrixOpposite_opposite, typeBMatrixWeight_opposite, mul_neg]
      using h (typeBMatrixOpposite i) j

/-- The diagonal entries in the split odd orthogonal algebra. -/
def typeBDiagonalCoordinate (h : ι → ℝ) : J → ℝ
  | .inl _ => 0
  | .inr (.inl i) => h i
  | .inr (.inr i) => -h i

omit [DecidableEq ι] [Fintype ι] in
@[simp] private theorem typeBDiagonalCoordinate_opposite (h : ι → ℝ) (i : J) :
    typeBDiagonalCoordinate h (typeBMatrixOpposite i) = -typeBDiagonalCoordinate h i := by
  rcases i with u | i | i <;> simp [typeBDiagonalCoordinate, typeBMatrixOpposite]

/-- Every diagonal of the form $(0,h,-h)$ is in the split odd orthogonal algebra.

Blueprint: classical_and_exceptional_groups.type_b_matrix_cartan
-/
theorem typeB_diagonal_mem (h : ι → ℝ) : diagonal (typeBDiagonalCoordinate h) ∈ typeB ι ℝ := by
  rw [mem_typeB_iff_opposite_entries]
  intro i j
  by_cases hij : i = j
  · subst j
    simp [mul_comm]
  · rw [diagonal_apply_ne _ (typeBMatrixOpposite_involutive.injective.ne (Ne.symm hij)),
      diagonal_apply_ne _ hij]
    simp

/-- Every diagonal matrix in the split odd orthogonal algebra has entries $(0,h,-h)$.

Blueprint: classical_and_exceptional_groups.type_b_matrix_cartan
-/
theorem typeB_diagonal_eq (X : typeB ι ℝ) (hX : (X : Mat).IsDiag) :
    (X : Mat) = diagonal (typeBDiagonalCoordinate (fun i ↦ (X : Mat) (.inr (.inl i)) (.inr (.inl i)))) := by
  have hopp (i : J) : (X : Mat) (typeBMatrixOpposite i) (typeBMatrixOpposite i) = -(X : Mat) i i := by
    have h := (mem_typeB_iff_opposite_entries (X : Mat)).mp X.property i i
    apply mul_right_cancel₀ (typeBMatrixWeight_ne_zero i)
    simpa only [neg_mul, mul_comm (typeBMatrixWeight i) _] using h
  ext i j
  by_cases hij : i = j
  · subst j
    rw [diagonal_apply_eq]
    rcases i with u | i | i
    · have h := hopp (.inl u)
      change (X : Mat) (.inl u) (.inl u) = -(X : Mat) (.inl u) (.inl u) at h
      change (X : Mat) (.inl u) (.inl u) = 0
      linarith
    · rfl
    · exact hopp (.inr (.inl i))
  · rw [hX hij, diagonal_apply_ne _ hij]

/-- The diagonal Lie subalgebra of the split odd orthogonal algebra. -/
def typeBDiagonalCartan : LieSubalgebra ℝ (typeB ι ℝ) where
  carrier := {X | (X : Mat).IsDiag}
  add_mem' := fun hX hY ↦ hX.add hY
  zero_mem' := Matrix.isDiag_zero
  smul_mem' := fun t _ hX ↦ hX.smul t
  lie_mem' := fun {X Y} hX hY ↦ by
    change ((X : Mat) * (Y : Mat) - (Y : Mat) * (X : Mat)).IsDiag
    rw [← hX.diagonal_diag, ← hY.diagonal_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact (Matrix.isDiag_diagonal _).sub (Matrix.isDiag_diagonal _)

theorem typeB_diagonal_bracket_entry (h : J → ℝ) (X : Mat) (i j : J) :
    ⁅diagonal h, X⁆ i j = (h i - h j) * X i j := by
  change ((diagonal h * X) - (X * diagonal h)) i j = _
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

omit [Fintype ι] in
theorem typeBDiagonalCoordinate_separates (i j : J) (hij : i ≠ j) :
    ∃ h : ι → ℝ, typeBDiagonalCoordinate h i ≠ typeBDiagonalCoordinate h j := by
  rcases i with u | i | i <;> rcases j with v | j | j
  · exact False.elim (hij (congrArg Sum.inl (Subsingleton.elim u v)))
  · exact ⟨Pi.single j 1, by simp [typeBDiagonalCoordinate]⟩
  · exact ⟨Pi.single j 1, by simp [typeBDiagonalCoordinate]⟩
  · exact ⟨Pi.single i 1, by simp [typeBDiagonalCoordinate]⟩
  · have hne : i ≠ j := fun h ↦ hij (by rw [h])
    exact ⟨Pi.single i 1, by simp [typeBDiagonalCoordinate, hne.symm]⟩
  · refine ⟨Pi.single i 1, ?_⟩
    by_cases h : i = j
    · subst j
      norm_num [typeBDiagonalCoordinate]
    · simp [typeBDiagonalCoordinate, Ne.symm h]
  · exact ⟨Pi.single i 1, by simp [typeBDiagonalCoordinate]⟩
  · refine ⟨Pi.single i 1, ?_⟩
    by_cases h : i = j
    · subst j
      norm_num [typeBDiagonalCoordinate]
    · simp [typeBDiagonalCoordinate, Ne.symm h]
  · have hne : i ≠ j := fun h ↦ hij (by rw [h])
    exact ⟨Pi.single i 1, by simp [typeBDiagonalCoordinate, hne.symm]⟩

/-- The diagonal Lie subalgebra of the split odd orthogonal algebra is a Cartan subalgebra.

Blueprint: classical_and_exceptional_groups.type_b_matrix_cartan
-/
theorem isCartanSubalgebra_typeBDiagonalCartan : (typeBDiagonalCartan (ι := ι)).IsCartanSubalgebra := by
  let a := typeBDiagonalCartan (ι := ι)
  let : IsLieAbelian a := ⟨by
    intro X Y
    apply Subtype.ext
    apply Subtype.ext
    have hX : ((X : typeB ι ℝ) : Mat).IsDiag := X.property
    have hY : ((Y : typeB ι ℝ) : Mat).IsDiag := Y.property
    change ((X : typeB ι ℝ) : Mat) * ((Y : typeB ι ℝ) : Mat) -
      ((Y : typeB ι ℝ) : Mat) * ((X : typeB ι ℝ) : Mat) = 0
    rw [← hX.diagonal_diag, ← hY.diagonal_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm, sub_self]⟩
  refine ⟨inferInstance, le_antisymm ?_ a.le_normalizer⟩
  intro X hX
  change (X : Mat).IsDiag
  intro i j hij
  obtain ⟨h, hh⟩ := typeBDiagonalCoordinate_separates i j hij
  let H : typeB ι ℝ := ⟨diagonal (typeBDiagonalCoordinate h), typeB_diagonal_mem h⟩
  have hH : H ∈ a := Matrix.isDiag_diagonal _
  have hHX : ((⁅H, X⁆ : typeB ι ℝ) : Mat).IsDiag :=
    (a.mem_normalizer_iff' X).mp hX H hH
  have hz := hHX hij
  change ⁅diagonal (typeBDiagonalCoordinate h), (X : Mat)⁆ i j = 0 at hz
  rw [typeB_diagonal_bracket_entry] at hz
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hh)

/-- The skew-adjoint matrix supported at a position and its opposite transpose. -/
def typeBMatrixRootVector (i j : J) : Mat :=
  Matrix.single i j 1 - (typeBMatrixWeight i / typeBMatrixWeight j) •
    Matrix.single (typeBMatrixOpposite j) (typeBMatrixOpposite i) 1

omit [Fintype ι] in
private theorem typeB_single_opposite (i j p q : J) :
    (Matrix.single i j (1 : ℝ)) (typeBMatrixOpposite q) (typeBMatrixOpposite p) =
      (Matrix.single (typeBMatrixOpposite j) (typeBMatrixOpposite i) (1 : ℝ)) p q := by
  have h₁ : i = typeBMatrixOpposite q ↔ typeBMatrixOpposite i = q := by
    constructor <;> intro h <;>
      simpa only [typeBMatrixOpposite_opposite] using congrArg typeBMatrixOpposite h
  have h₂ : j = typeBMatrixOpposite p ↔ typeBMatrixOpposite j = p := by
    constructor <;> intro h <;>
      simpa only [typeBMatrixOpposite_opposite] using congrArg typeBMatrixOpposite h
  simp only [Matrix.single_apply, h₁, h₂, and_comm]

/-- The paired matrix unit is skew-adjoint for the split form.

Blueprint: classical_and_exceptional_groups.type_b_matrix_cartan
-/
theorem typeBMatrixRootVector_mem (i j : J) : typeBMatrixRootVector i j ∈ typeB ι ℝ := by
  rw [mem_typeB_iff_opposite_entries]
  intro p q
  let T := (Matrix.single i j (1 : ℝ)) p q
  let U := (Matrix.single (typeBMatrixOpposite j) (typeBMatrixOpposite i) (1 : ℝ)) p q
  let c := typeBMatrixWeight i / typeBMatrixWeight j
  simp only [typeBMatrixRootVector, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    typeB_single_opposite, typeBMatrixOpposite_opposite]
  change (U - c * T) * typeBMatrixWeight q = -(typeBMatrixWeight p * (T - c * U))
  have hT : c * T * typeBMatrixWeight q = typeBMatrixWeight p * T := by
    by_cases h : i = p ∧ j = q
    · rcases h with ⟨rfl, rfl⟩
      simp only [T, c, Matrix.single_apply_same, mul_one]
      exact div_mul_cancel₀ _ (typeBMatrixWeight_ne_zero j)
    · simp [T, h]
  have hU : U * typeBMatrixWeight q = typeBMatrixWeight p * (c * U) := by
    by_cases h : typeBMatrixOpposite j = p ∧ typeBMatrixOpposite i = q
    · rcases h with ⟨rfl, rfl⟩
      simp only [U, c, Matrix.single_apply_same, mul_one, one_mul, typeBMatrixWeight_opposite]
      rw [mul_comm (typeBMatrixWeight j), div_mul_cancel₀ _ (typeBMatrixWeight_ne_zero j)]
    · simp [U, h]
  rw [sub_mul, hU, hT]
  ring

omit [Fintype ι] in
/-- The designated matrix entry is one unless the position is its own opposite transpose.

Blueprint: classical_and_exceptional_groups.type_b_matrix_cartan
-/
theorem typeBMatrixRootVector_apply (i j : J) (h : i ≠ typeBMatrixOpposite j) :
    typeBMatrixRootVector i j i j = 1 := by
  simp [typeBMatrixRootVector, Ne.symm h]

private theorem typeB_diagonal_bracket_single (h : J → ℝ) (i j : J) :
    ⁅diagonal h, Matrix.single i j (1 : ℝ)⁆ = (h i - h j) • Matrix.single i j 1 := by
  ext p q
  rw [typeB_diagonal_bracket_entry, Matrix.smul_apply, smul_eq_mul]
  by_cases he : i = p ∧ j = q
  · obtain ⟨rfl, rfl⟩ := he
    rfl
  · simp [he]

/-- Each paired matrix unit has weight equal to the difference of its diagonal coordinates.

Blueprint: classical_and_exceptional_groups.type_b_matrix_cartan
-/
theorem lie_typeBMatrixRootVector (h : ι → ℝ) (i j : J) :
    ⁅diagonal (typeBDiagonalCoordinate h), typeBMatrixRootVector i j⁆ =
      (typeBDiagonalCoordinate h i - typeBDiagonalCoordinate h j) • typeBMatrixRootVector i j := by
  simp only [typeBMatrixRootVector, lie_sub, lie_smul, typeB_diagonal_bracket_single,
    typeBDiagonalCoordinate_opposite, neg_sub_neg, smul_sub, smul_smul, mul_comm]

/-- The paired matrix units span the split odd orthogonal algebra.

Blueprint: classical_and_exceptional_groups.type_b_matrix_cartan
-/
theorem typeB_eq_sum_rootVectors (X : typeB ι ℝ) :
    (X : Mat) = (1 / 2 : ℝ) • ∑ i, ∑ j, (X : Mat) i j • typeBMatrixRootVector i j := by
  ext p q
  have he : (X : Mat) (typeBMatrixOpposite q) (typeBMatrixOpposite p) *
      (typeBMatrixWeight q / typeBMatrixWeight p) = -(X : Mat) p q := by
    rw [← mul_div_assoc, (mem_typeB_iff_opposite_entries _).mp X.property p q, neg_div,
      mul_comm (typeBMatrixWeight p), mul_div_cancel_right₀ _ (typeBMatrixWeight_ne_zero p)]
  have hsum (a b : J) (f : J → J → ℝ) :
      (∑ i, ∑ j, if j = b ∧ i = a then f i j else 0) = f a b := by
    simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Matrix.smul_apply, Matrix.sum_apply, typeBMatrixRootVector, Matrix.sub_apply,
    smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Matrix.single_apply, mul_ite, mul_zero, mul_one]
  have hswap (i j : J) : (i = p ∧ j = q) ↔ (j = q ∧ i = p) := and_comm
  have hOpp (i j : J) : (typeBMatrixOpposite j = p ∧ typeBMatrixOpposite i = q) ↔
      (j = typeBMatrixOpposite p ∧ i = typeBMatrixOpposite q) := by
    constructor <;> intro h <;> exact
      ⟨by simpa only [typeBMatrixOpposite_opposite] using congrArg typeBMatrixOpposite h.1,
       by simpa only [typeBMatrixOpposite_opposite] using congrArg typeBMatrixOpposite h.2⟩
  have hfirst : (∑ i, ∑ j, if i = p ∧ j = q then (X : Mat) i j else 0) = (X : Mat) p q := by
    simp_rw [hswap]
    exact hsum p q _
  rw [hfirst]
  simp_rw [hOpp]
  rw [hsum (typeBMatrixOpposite q) (typeBMatrixOpposite p)]
  simp only [typeBMatrixWeight_opposite, he]
  ring

/-- The standard diagonal Cartan of the split odd orthogonal algebra is splitting.

Blueprint: classical_and_exceptional_groups.type_b_matrix_cartan
-/
theorem isTriangularizable_typeBDiagonalCartan :
    LieModule.IsTriangularizable ℝ (typeBDiagonalCartan (ι := ι)) (typeB ι ℝ) := by
  let a := typeBDiagonalCartan (ι := ι)
  refine ⟨fun H ↦ ?_⟩
  let h : ι → ℝ := fun i ↦ ((H : typeB ι ℝ) : Mat) (.inr (.inl i)) (.inr (.inl i))
  let T := LieModule.toEnd ℝ a (typeB ι ℝ) H
  let W := ⨆ μ : ℝ, T.maxGenEigenspace μ
  let R (i j : J) : typeB ι ℝ := ⟨typeBMatrixRootVector i j, typeBMatrixRootVector_mem i j⟩
  have hm (i j : J) : R i j ∈ W := by
    let μ := typeBDiagonalCoordinate h i - typeBDiagonalCoordinate h j
    apply (le_iSup (fun μ : ℝ ↦ T.maxGenEigenspace μ) μ)
    apply Module.End.eigenspace_le_maxGenEigenspace
    apply Module.End.mem_eigenspace_iff.mpr
    apply Subtype.ext
    change ⁅((H : typeB ι ℝ) : Mat), typeBMatrixRootVector i j⁆ = μ • typeBMatrixRootVector i j
    rw [typeB_diagonal_eq (H : typeB ι ℝ) H.property, lie_typeBMatrixRootVector]
  change W = ⊤
  apply top_unique
  intro X _
  let Y : typeB ι ℝ := (1 / 2 : ℝ) • ∑ i, ∑ j, (X : Mat) i j • R i j
  have hY : Y ∈ W := W.smul_mem _ (Submodule.sum_mem _ fun i _ ↦
    Submodule.sum_mem _ fun j _ ↦ W.smul_mem _ (hm i j))
  have hXY : X = Y := by
    apply Subtype.ext
    let I := (typeB ι ℝ).incl.toLinearMap
    change I X = I Y
    simp only [Y, map_smul, map_sum]
    exact typeB_eq_sum_rootVectors X
  exact hXY.symm ▸ hY

end Langlands.ClassicalAndExceptionalGroups

import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.DiagonalBracket
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Linarith

/-! # The diagonal Cartan in the split even orthogonal matrix algebra -/

noncomputable section

open Matrix LieAlgebra LieAlgebra.Orthogonal
open scoped Matrix

namespace Langlands.ClassicalAndExceptionalGroups

variable {ι : Type*}

local notation "J" => ι ⊕ ι
local notation "Mat" => Matrix J J ℝ

/-- Exchange the two indices of each hyperbolic pair. -/
def typeDMatrixOpposite : J → J
  | .inl i => .inr i
  | .inr i => .inl i

@[simp] theorem typeDMatrixOpposite_opposite (i : J) :
    typeDMatrixOpposite (typeDMatrixOpposite i) = i := by
  rcases i with i | i <;> rfl

variable [DecidableEq ι]

private theorem typeD_JD_entry (i j : J) :
    JD ι ℝ i j = if typeDMatrixOpposite i = j then 1 else 0 := by
  rcases i with i | i <;> rcases j with j | j <;>
    simp [JD, typeDMatrixOpposite, Matrix.one_apply]

variable [Fintype ι]

attribute [local instance] LieRing.ofAssociativeRing

private theorem typeD_JD_mul_entry (X : Mat) (i j : J) :
    (JD ι ℝ * X) i j = X (typeDMatrixOpposite i) j := by
  simp only [Matrix.mul_apply, typeD_JD_entry, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem typeD_mul_JD_entry (X : Mat) (i j : J) :
    (X * JD ι ℝ) i j = X i (typeDMatrixOpposite j) := by
  have h (k : J) : typeDMatrixOpposite k = j ↔ k = typeDMatrixOpposite j := by
    constructor
    · intro he
      simpa only [typeDMatrixOpposite_opposite] using congrArg typeDMatrixOpposite he
    · intro he
      rw [he, typeDMatrixOpposite_opposite]
  simp only [Matrix.mul_apply, typeD_JD_entry, mul_ite, mul_zero, mul_one, h,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The skew-adjoint equations in the even hyperbolic coordinates.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem mem_typeD_iff_opposite_entries (X : Mat) : X ∈ typeD ι ℝ ↔
    ∀ i j : J, X (typeDMatrixOpposite j) (typeDMatrixOpposite i) = -X i j := by
  change X ∈ skewAdjointMatricesLieSubalgebra (JD ι ℝ) ↔ _
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change Xᵀ * JD ι ℝ = JD ι ℝ * (-X) ↔ _
  constructor
  · intro h i j
    have he := congrArg (fun A : Mat ↦ A (typeDMatrixOpposite i) j) h
    simpa only [typeD_mul_JD_entry, typeD_JD_mul_entry, Matrix.transpose_apply,
      Matrix.neg_apply, typeDMatrixOpposite_opposite] using he
  · intro h
    ext i j
    simpa only [typeD_mul_JD_entry, typeD_JD_mul_entry, Matrix.transpose_apply,
      Matrix.neg_apply, typeDMatrixOpposite_opposite] using h (typeDMatrixOpposite i) j

omit [DecidableEq ι] [Fintype ι] in
@[simp] private theorem typeDDiagonalCoordinate_opposite (h : ι → ℝ) (i : J) :
    signedDiagonalCoordinate h (typeDMatrixOpposite i) = -signedDiagonalCoordinate h i := by
  rcases i with i | i <;> simp [signedDiagonalCoordinate, typeDMatrixOpposite]

/-- Every diagonal of the form $(h,-h)$ belongs to the even orthogonal algebra.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem typeD_diagonal_mem (h : ι → ℝ) : diagonal (signedDiagonalCoordinate h) ∈ typeD ι ℝ := by
  rw [mem_typeD_iff_opposite_entries]
  intro i j
  by_cases hij : i = j
  · subst j
    simp
  · have ho : Function.Involutive (@typeDMatrixOpposite ι) := typeDMatrixOpposite_opposite
    rw [diagonal_apply_ne _ (ho.injective.ne (Ne.symm hij)),
      diagonal_apply_ne _ hij, neg_zero]

/-- Every diagonal element has its second set of entries determined by the first.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem typeD_diagonal_eq (X : typeD ι ℝ) (hX : (X : Mat).IsDiag) :
    (X : Mat) = diagonal (signedDiagonalCoordinate (fun i ↦ (X : Mat) (.inl i) (.inl i))) := by
  ext i j
  by_cases hij : i = j
  · subst j
    rw [diagonal_apply_eq]
    rcases i with i | i
    · rfl
    · exact (mem_typeD_iff_opposite_entries (X : Mat)).mp X.property (.inl i) (.inl i)
  · rw [hX hij, diagonal_apply_ne _ hij]

/-- The diagonal Lie subalgebra of the split even orthogonal algebra. -/
def typeDDiagonalCartan : LieSubalgebra ℝ (typeD ι ℝ) :=
  diagonalPart (typeD ι ℝ)

/-- The diagonal Lie subalgebra of the split even orthogonal algebra is a Cartan subalgebra.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem isCartanSubalgebra_typeDDiagonalCartan : (typeDDiagonalCartan (ι := ι)).IsCartanSubalgebra :=
  isCartanSubalgebra_diagonalPart (typeD ι ℝ) signedDiagonalCoordinate
    typeD_diagonal_mem signedDiagonalCoordinate_separates

/-- The paired matrix unit at an even orthogonal root position. -/
def typeDMatrixRootVector (i j : J) : Mat :=
  Matrix.single i j 1 - Matrix.single (typeDMatrixOpposite j) (typeDMatrixOpposite i) 1

omit [Fintype ι] in
private theorem typeD_single_opposite (i j p q : J) :
    (Matrix.single i j (1 : ℝ)) (typeDMatrixOpposite q) (typeDMatrixOpposite p) =
      (Matrix.single (typeDMatrixOpposite j) (typeDMatrixOpposite i) (1 : ℝ)) p q := by
  have h₁ : i = typeDMatrixOpposite q ↔ typeDMatrixOpposite i = q := by
    constructor <;> intro h <;>
      simpa only [typeDMatrixOpposite_opposite] using congrArg typeDMatrixOpposite h
  have h₂ : j = typeDMatrixOpposite p ↔ typeDMatrixOpposite j = p := by
    constructor <;> intro h <;>
      simpa only [typeDMatrixOpposite_opposite] using congrArg typeDMatrixOpposite h
  simp only [Matrix.single_apply, h₁, h₂, and_comm]

/-- Each paired matrix unit is skew-adjoint for the even split form.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem typeDMatrixRootVector_mem (i j : J) : typeDMatrixRootVector i j ∈ typeD ι ℝ := by
  rw [mem_typeD_iff_opposite_entries]
  intro p q
  simp only [typeDMatrixRootVector, Matrix.sub_apply, typeD_single_opposite,
    typeDMatrixOpposite_opposite, neg_sub]

omit [Fintype ι] in
theorem typeDMatrixRootVector_apply (i j : J) (h : i ≠ typeDMatrixOpposite j) :
    typeDMatrixRootVector i j i j = 1 := by
  simp [typeDMatrixRootVector, Ne.symm h]

private theorem typeD_diagonal_bracket_single (h : J → ℝ) (i j : J) :
    ⁅diagonal h, Matrix.single i j (1 : ℝ)⁆ = (h i - h j) • Matrix.single i j 1 := by
  ext p q
  rw [Langlands.diagonal_lie_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases he : i = p ∧ j = q
  · obtain ⟨rfl, rfl⟩ := he
    rfl
  · simp [he]

/-- Each paired matrix unit has weight equal to the difference of its diagonal coordinates.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem lie_typeDMatrixRootVector (h : ι → ℝ) (i j : J) :
    ⁅diagonal (signedDiagonalCoordinate h), typeDMatrixRootVector i j⁆ =
      (signedDiagonalCoordinate h i - signedDiagonalCoordinate h j) • typeDMatrixRootVector i j := by
  simp only [typeDMatrixRootVector, lie_sub, lie_smul, typeD_diagonal_bracket_single,
    typeDDiagonalCoordinate_opposite, neg_sub_neg, smul_sub]

/-- The paired matrix units span the split even orthogonal algebra.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem typeD_eq_sum_rootVectors (X : typeD ι ℝ) :
    (X : Mat) = (1 / 2 : ℝ) • ∑ i, ∑ j, (X : Mat) i j • typeDMatrixRootVector i j := by
  ext p q
  have he := (mem_typeD_iff_opposite_entries (X : Mat)).mp X.property p q
  have hsum (a b : J) (f : J → J → ℝ) :
      (∑ i, ∑ j, if j = b ∧ i = a then f i j else 0) = f a b := by
    simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Matrix.smul_apply, Matrix.sum_apply, typeDMatrixRootVector, Matrix.sub_apply,
    smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Matrix.single_apply, mul_ite, mul_zero, mul_one]
  have hswap (i j : J) : (i = p ∧ j = q) ↔ (j = q ∧ i = p) := and_comm
  have hOpp (i j : J) : (typeDMatrixOpposite j = p ∧ typeDMatrixOpposite i = q) ↔
      (j = typeDMatrixOpposite p ∧ i = typeDMatrixOpposite q) := by
    constructor <;> intro h <;> exact
      ⟨by simpa only [typeDMatrixOpposite_opposite] using congrArg typeDMatrixOpposite h.1,
       by simpa only [typeDMatrixOpposite_opposite] using congrArg typeDMatrixOpposite h.2⟩
  have hfirst : (∑ i, ∑ j, if i = p ∧ j = q then (X : Mat) i j else 0) = (X : Mat) p q := by
    simp_rw [hswap]
    exact hsum p q _
  rw [hfirst]
  simp_rw [hOpp]
  have hsecond : (∑ i, ∑ j, if j = typeDMatrixOpposite p ∧ i = typeDMatrixOpposite q
      then (X : Mat) i j else 0) = (X : Mat) (typeDMatrixOpposite q) (typeDMatrixOpposite p) :=
    hsum (typeDMatrixOpposite q) (typeDMatrixOpposite p) (X : Mat)
  rw [hsecond, he]
  ring

/-- The standard diagonal Cartan of the split even orthogonal algebra is splitting.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem isTriangularizable_typeDDiagonalCartan :
    LieModule.IsTriangularizable ℝ (typeDDiagonalCartan (ι := ι)) (typeD ι ℝ) := by
  let a := typeDDiagonalCartan (ι := ι)
  refine ⟨fun H ↦ ?_⟩
  let h : ι → ℝ := fun i ↦ ((H : typeD ι ℝ) : Mat) (.inl i) (.inl i)
  let T := LieModule.toEnd ℝ a (typeD ι ℝ) H
  let W := ⨆ μ : ℝ, T.maxGenEigenspace μ
  let R (i j : J) : typeD ι ℝ := ⟨typeDMatrixRootVector i j, typeDMatrixRootVector_mem i j⟩
  have hm (i j : J) : R i j ∈ W := by
    let μ := signedDiagonalCoordinate h i - signedDiagonalCoordinate h j
    apply (le_iSup (fun μ : ℝ ↦ T.maxGenEigenspace μ) μ)
    apply Module.End.eigenspace_le_maxGenEigenspace
    apply Module.End.mem_eigenspace_iff.mpr
    apply Subtype.ext
    change ⁅((H : typeD ι ℝ) : Mat), typeDMatrixRootVector i j⁆ = μ • typeDMatrixRootVector i j
    rw [typeD_diagonal_eq (H : typeD ι ℝ) H.property, lie_typeDMatrixRootVector]
  change W = ⊤
  apply top_unique
  intro X _
  let Y : typeD ι ℝ := (1 / 2 : ℝ) • ∑ i, ∑ j, (X : Mat) i j • R i j
  have hY : Y ∈ W := W.smul_mem _ (Submodule.sum_mem _ fun i _ ↦
    Submodule.sum_mem _ fun j _ ↦ W.smul_mem _ (hm i j))
  have hXY : X = Y := by
    apply Subtype.ext
    let I := (typeD ι ℝ).incl.toLinearMap
    change I X = I Y
    simp only [Y, map_smul, map_sum]
    exact typeD_eq_sum_rootVectors X
  exact hXY.symm ▸ hY

private def typeDOppositeLieEquiv : Mat ≃ₗ⁅ℝ⁆ Mat :=
  Matrix.reindexLieEquiv (Function.Involutive.toPerm typeDMatrixOpposite typeDMatrixOpposite_opposite)

private theorem typeDOppositeLieEquiv_apply (X : Mat) (i j : J) :
    typeDOppositeLieEquiv X i j = X (typeDMatrixOpposite i) (typeDMatrixOpposite j) := rfl

private theorem typeDOppositeLieEquiv_mem (X : typeD ι ℝ) :
    typeDOppositeLieEquiv (X : Mat) ∈ typeD ι ℝ := by
  rw [mem_typeD_iff_opposite_entries]
  intro i j
  simpa only [typeDOppositeLieEquiv_apply, typeDMatrixOpposite_opposite] using
    (mem_typeD_iff_opposite_entries (X : Mat)).mp X.property
      (typeDMatrixOpposite i) (typeDMatrixOpposite j)

/-- The Cartan involution exchanges the coordinates of each hyperbolic pair. -/
def typeDMatrixInvolution : typeD ι ℝ ≃ₗ⁅ℝ⁆ typeD ι ℝ where
  toFun X := ⟨typeDOppositeLieEquiv (X : Mat), typeDOppositeLieEquiv_mem X⟩
  invFun X := ⟨typeDOppositeLieEquiv (X : Mat), typeDOppositeLieEquiv_mem X⟩
  left_inv X := by
    apply Subtype.ext
    ext i j
    simp only [typeDOppositeLieEquiv_apply, typeDMatrixOpposite_opposite]
  right_inv X := by
    apply Subtype.ext
    ext i j
    simp only [typeDOppositeLieEquiv_apply, typeDMatrixOpposite_opposite]
  map_add' X Y := Subtype.ext (typeDOppositeLieEquiv.map_add (X : Mat) (Y : Mat))
  map_smul' c X := Subtype.ext (typeDOppositeLieEquiv.map_smul c (X : Mat))
  map_lie' {X Y} := Subtype.ext (typeDOppositeLieEquiv.map_lie (X : Mat) (Y : Mat))

theorem typeDMatrixInvolution_involutive :
    Function.Involutive (typeDMatrixInvolution (ι := ι)) := typeDMatrixInvolution.left_inv

theorem typeDMatrixInvolution_matrix (X : typeD ι ℝ) :
    (typeDMatrixInvolution X : Mat) = -(X : Mat)ᵀ := by
  ext i j
  exact (mem_typeD_iff_opposite_entries (X : Mat)).mp X.property j i

/-- The Cartan involution negates the even diagonal split Cartan.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem typeDMatrixInvolution_apply_diagonal (X : typeDDiagonalCartan (ι := ι)) :
    typeDMatrixInvolution (X : typeD ι ℝ) = -(X : typeD ι ℝ) := by
  apply Subtype.ext
  change (typeDMatrixInvolution X.val : Mat) = -(X.val : Mat)
  rw [typeDMatrixInvolution_matrix, ← X.property.diagonal_diag, Matrix.diagonal_transpose]

end Langlands.ClassicalAndExceptionalGroups

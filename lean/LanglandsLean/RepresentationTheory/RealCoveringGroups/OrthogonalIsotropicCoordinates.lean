import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicRootSpaces
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalBlockBorel
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Isotropic coordinates for the paired compact rotation planes -/

noncomputable section

open Matrix LieAlgebra.Orthogonal

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "J" => ι ⊕ ι
local notation "J₁" => Unit ⊕ (ι ⊕ ι)
local notation "M" => Matrix ι ι ℂ

/-- The involution exchanging the two members of each coordinate pair.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
def orthogonalEvenOpposite : J → J
  | .inl i => .inr i
  | .inr i => .inl i

omit [Fintype ι] [DecidableEq ι] in
/-- Interchanging the two coordinates in each pair is an involution.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem orthogonalEvenOpposite_involutive :
    Function.Involutive (orthogonalEvenOpposite (ι := ι)) := by
  rintro (i | i) <;> rfl

/-- The involution in odd dimension, extending the interchange of the
coordinate pairs and fixing the remaining coordinate.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
def orthogonalOddOpposite : Unit ⊕ J → Unit ⊕ J
  | .inl u => .inl u
  | .inr i => .inr (orthogonalEvenOpposite i)

omit [Fintype ι] [DecidableEq ι] in
/-- The opposite map is an involution in odd dimension.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem orthogonalOddOpposite_involutive :
    Function.Involutive (orthogonalOddOpposite (ι := ι)) := by
  rintro (u | x)
  · rfl
  · exact congrArg Sum.inr (orthogonalEvenOpposite_involutive x)

omit [Fintype ι] in
private theorem pairing_even :
    orthogonalPairingMatrix (orthogonalEvenOpposite (ι := ι)) = JD ι ℂ := by
  ext (i | i) (j | j) <;> simp [orthogonalPairingMatrix, orthogonalEvenOpposite, JD, Matrix.one_apply]

omit [Fintype ι] in
private theorem pairing_odd :
    orthogonalPairingMatrix (orthogonalOddOpposite (ι := ι)) =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (JD ι ℂ) := by
  ext (u | i) (v | j) <;>
    simp [orthogonalPairingMatrix, orthogonalOddOpposite, ← pairing_even]

/-- The columns of the change of basis are $e_i+i e_i'$ and
$(e_i-i e_i')/2$ in each coordinate plane.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
def orthogonalIsotropicChange : Matrix J J ℂ :=
  Matrix.fromBlocks (1 : M) ((2 : ℂ)⁻¹ • (1 : M)) (Complex.I • (1 : M))
    ((-Complex.I / 2) • (1 : M))

private theorem scalar_identity_mul (a b : ℂ) : (a • (1 : M)) * (b • (1 : M)) = (a * b) • (1 : M) := by
  rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]

omit [Fintype ι] in
private theorem scalar_identity_add (a b : ℂ) : (a • (1 : M)) + (b • (1 : M)) = (a + b) • (1 : M) :=
  (add_smul a b (1 : M)).symm

private theorem orthogonalIsotropicChange_gram :
    (orthogonalIsotropicChange (ι := ι))ᵀ * orthogonalIsotropicChange =
      orthogonalPairingMatrix orthogonalEvenOpposite := by
  rw [pairing_even, orthogonalIsotropicChange, Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_one, Matrix.transpose_smul, Matrix.fromBlocks_multiply, mul_one, one_mul,
    scalar_identity_mul, JD]
  have hmain : (1 : M) + (Complex.I * Complex.I) • (1 : M) =
      ((1 : ℂ) + Complex.I * Complex.I) • (1 : M) := by
    rw [add_smul, one_smul]
  rw [hmain, scalar_identity_add, scalar_identity_add, scalar_identity_add]
  have h₁ : (1 : ℂ) + Complex.I * Complex.I = 0 := by rw [Complex.I_mul_I]; ring
  have h₂ : (2 : ℂ)⁻¹ + Complex.I * (-Complex.I / 2) = 1 := by
    linear_combination (-1/2 : ℂ) * Complex.I_mul_I
  have h₃ : (2 : ℂ)⁻¹ + (-Complex.I / 2) * Complex.I = 1 := by
    rw [mul_comm (-Complex.I / 2)]
    exact h₂
  have h₄ : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ + (-Complex.I / 2) * (-Complex.I / 2) = 0 := by
    linear_combination (1/4 : ℂ) * Complex.I_mul_I
  simp only [h₁, h₂, h₃, h₄, zero_smul, one_smul]

private def pairingEvenInverse : Matrix J J ℂ :=
  (orthogonalPairingMatrix orthogonalEvenOpposite) * (orthogonalIsotropicChange (ι := ι))ᵀ

private theorem pairingEvenInverse_mul :
    pairingEvenInverse (ι := ι) * orthogonalIsotropicChange = 1 := by
  rw [pairingEvenInverse, mul_assoc, orthogonalIsotropicChange_gram, pairing_even, JD,
    Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

@[instance_reducible] private def invertibleOrthogonalIsotropicChange :
    Invertible (orthogonalIsotropicChange (ι := ι)) :=
  invertibleOfLeftInverse _ _ pairingEvenInverse_mul

/-- Right multiplication by the paired isotropic change of basis is injective. -/
theorem orthogonalIsotropicChange_mul_right_cancel {X Y : Matrix J J ℂ}
    (h : X * orthogonalIsotropicChange = Y * orthogonalIsotropicChange) : X = Y := by
  let := invertibleOrthogonalIsotropicChange (ι := ι)
  exact (Matrix.mul_left_inj_of_invertible (A := orthogonalIsotropicChange)).mp h

private def oddIsotropicChange : Matrix (Unit ⊕ J) (Unit ⊕ J) ℂ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 orthogonalIsotropicChange

@[instance_reducible] private def invertibleOddIsotropicChange : Invertible (oddIsotropicChange (ι := ι)) :=
  invertibleOfLeftInverse _ (Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 pairingEvenInverse) (by
    rw [oddIsotropicChange, Matrix.fromBlocks_multiply, pairingEvenInverse_mul]
    simp [Matrix.fromBlocks_one])

private theorem oddIsotropicChange_gram :
    (oddIsotropicChange (ι := ι))ᵀ * oddIsotropicChange =
      orthogonalPairingMatrix orthogonalOddOpposite := by
  rw [oddIsotropicChange, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, pairing_odd]
  simp [orthogonalIsotropicChange_gram, pairing_even]

/-- A linear combination of the skew generators in the disjoint planes.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
def orthogonalEvenPlane (s : ι → ℂ) : Matrix J J ℂ :=
  Matrix.fromBlocks 0 (Matrix.diagonal s) (-Matrix.diagonal s) 0

/-- The diagonal with the negatives of the coefficients on the first
isotropic coordinates, and the coefficients on their opposites.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
def orthogonalOppositeDiagonal (s : ι → ℂ) : Matrix J J ℂ :=
  Matrix.fromBlocks (-Matrix.diagonal s) 0 0 (Matrix.diagonal s)

omit [Fintype ι] in
/-- The skew matrix supported on one coordinate plane is the corresponding
coordinate combination of the simultaneous rotation directions.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem orthogonalEvenPlane_single (i : ι) :
    orthogonalEvenPlane (Pi.single i 1) =
      Matrix.single (Sum.inl i) (Sum.inr i) 1 -
        Matrix.single (Sum.inr i) (Sum.inl i) 1 := by
  ext (a | a) (b | b) <;> by_cases ha : a = i <;> by_cases hb : b = i <;>
    simp [orthogonalEvenPlane, Matrix.diagonal_apply,
      Pi.single_apply, ha, hb, Ne.symm, eq_comm]

private theorem imaginaryPlane_mul_change (s : ι → ℂ) :
    (Complex.I • orthogonalEvenPlane s) * orthogonalIsotropicChange =
      orthogonalIsotropicChange * orthogonalOppositeDiagonal s := by
  rw [orthogonalEvenPlane, orthogonalIsotropicChange, orthogonalOppositeDiagonal, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [smul_zero, zero_add, add_zero, mul_one, one_mul, smul_mul_assoc,
    mul_smul_comm, smul_smul, smul_neg, mul_neg]
  have hI : (-Complex.I / 2) * Complex.I = (2 : ℂ)⁻¹ := by
    linear_combination (-1/2 : ℂ) * Complex.I_mul_I
  have h' : -((2 : ℂ)⁻¹ * Complex.I) = -Complex.I / 2 := by ring
  simp [Complex.I_mul_I, hI, ← neg_smul, h', neg_one_smul, Matrix.diagonal_neg]

private theorem oddPlane_mul_change (s : ι → ℂ) :
    (Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 (Complex.I • orthogonalEvenPlane s)) *
      oddIsotropicChange =
    oddIsotropicChange * Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 (orthogonalOppositeDiagonal s) := by
  rw [oddIsotropicChange, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, imaginaryPlane_mul_change]

private theorem exists_basis_eq_columns_of_invertible {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Matrix κ κ ℂ) [Invertible P] :
    ∃ b : Module.Basis κ ℂ (κ → ℂ), ∀ i, b i = P.col i := by
  let e : (κ → ℂ) ≃ₗ[ℂ] (κ → ℂ) :=
    LinearEquiv.ofLinearMap (f := P.toLin') (g := P⁻¹.toLin')
      (by rw [← Matrix.toLin'_mul, Matrix.mul_inv_of_invertible, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, Matrix.inv_mul_of_invertible, Matrix.toLin'_one])
  refine ⟨(Pi.basisFun ℂ κ).map e, fun i ↦ ?_⟩
  change P.toLin' (Pi.basisFun ℂ κ i) = _
  rw [Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]

private theorem matrix_toLin'_apply_col_of_mul_diagonal {κ : Type*} [Fintype κ]
    [DecidableEq κ] (X P : Matrix κ κ ℂ) (d : κ → ℂ)
    (h : X * P = P * Matrix.diagonal d) (i : κ) :
    X.toLin' (P.col i) = d i • P.col i := by
  ext j
  have he := congrArg (fun A : Matrix κ κ ℂ ↦ A j i) h
  rw [Matrix.mul_diagonal] at he
  simpa only [Matrix.toLin'_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.col_apply, Pi.smul_apply, smul_eq_mul, mul_comm (d i)] using he

/-- The columns of the even isotropic change of basis give one common
eigenbasis for all imaginary disjoint plane generators.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem exists_orthogonalIsotropicEvenBasis :
    ∃ b : Module.Basis J ℂ (J → ℂ),
      (∀ i, b (.inl i) = Pi.basisFun ℂ J (.inl i) + Complex.I • Pi.basisFun ℂ J (.inr i)) ∧
      (∀ i, b (.inr i) = (2 : ℂ)⁻¹ •
        (Pi.basisFun ℂ J (.inl i) - Complex.I • Pi.basisFun ℂ J (.inr i))) ∧
      ∀ (s : ι → ℂ) (x : J),
        (Complex.I • orthogonalEvenPlane s).toLin' (b x) =
          Sum.elim (fun i ↦ -s i) s x • b x := by
  let P := orthogonalIsotropicChange (ι := ι)
  let : Invertible P := invertibleOrthogonalIsotropicChange
  obtain ⟨b, hb⟩ := exists_basis_eq_columns_of_invertible P
  refine ⟨b, ?_, ?_, ?_⟩
  · intro i
    rw [hb]
    ext (j | j) <;> by_cases he : j = i <;>
      simp [P, orthogonalIsotropicChange, Pi.basisFun_apply, Matrix.col_apply, he]
  · intro i
    rw [hb]
    ext (j | j) <;> by_cases he : j = i <;>
      simp [P, orthogonalIsotropicChange, Pi.basisFun_apply, Matrix.col_apply, he] <;> ring
  · intro s x
    rw [hb]
    apply matrix_toLin'_apply_col_of_mul_diagonal
    have hdiag : orthogonalOppositeDiagonal s = Matrix.diagonal (Sum.elim (fun i ↦ -s i) s) := by
      ext (i | i) (j | j) <;> simp [orthogonalOppositeDiagonal, Matrix.diagonal_apply]
    rw [← hdiag]
    exact imaginaryPlane_mul_change s

/-- The columns in odd dimension simultaneously diagonalize the same
imaginary plane generators and have weight zero on the remaining line.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem exists_orthogonalIsotropicOddBasis :
    ∃ b : Module.Basis (Unit ⊕ J) ℂ (Unit ⊕ J → ℂ),
      (∀ i, b (.inr (.inl i)) = Pi.basisFun ℂ (Unit ⊕ J) (.inr (.inl i)) +
        Complex.I • Pi.basisFun ℂ (Unit ⊕ J) (.inr (.inr i))) ∧
      (∀ i, b (.inr (.inr i)) = (2 : ℂ)⁻¹ • (Pi.basisFun ℂ (Unit ⊕ J) (.inr (.inl i)) -
        Complex.I • Pi.basisFun ℂ (Unit ⊕ J) (.inr (.inr i)))) ∧
      ∀ (s : ι → ℂ) (x : Unit ⊕ J),
        (Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) 0 0
          (Complex.I • orthogonalEvenPlane s)).toLin' (b x) =
            Sum.elim (fun _ ↦ 0) (Sum.elim (fun i ↦ -s i) s) x • b x := by
  let P := oddIsotropicChange (ι := ι)
  let : Invertible P := invertibleOddIsotropicChange
  obtain ⟨b, hb⟩ := exists_basis_eq_columns_of_invertible P
  refine ⟨b, ?_, ?_, ?_⟩
  · intro i
    rw [hb]
    ext (z | j)
    · simp [P, oddIsotropicChange, Matrix.col_apply, Pi.basisFun_apply]
    · cases j <;> simp [P, oddIsotropicChange, orthogonalIsotropicChange, Matrix.col_apply,
        Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply]
  · intro i
    rw [hb]
    ext (z | j)
    · simp [P, oddIsotropicChange, Matrix.col_apply, Pi.basisFun_apply]
    · cases j <;> simp [P, oddIsotropicChange, orthogonalIsotropicChange, Matrix.col_apply,
        Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply] <;> split_ifs <;> ring
  · intro s x
    rw [hb]
    apply matrix_toLin'_apply_col_of_mul_diagonal
    have hdiag : Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 (orthogonalOppositeDiagonal s) =
        Matrix.diagonal (Sum.elim (fun _ ↦ 0) (Sum.elim (fun i ↦ -s i) s)) := by
      ext (i | i) (j | j) <;> try cases i <;> try cases j <;>
        simp [orthogonalOppositeDiagonal, Matrix.diagonal_apply]
    rw [← hdiag]
    exact oddPlane_mul_change s

set_option maxHeartbeats 120000 in
private theorem exists_lieEquiv_of_gram
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P Q : Matrix κ κ ℂ) (hP : Invertible P) (hGram : Pᵀ * P = Q) :
    ∃ f : so κ ℂ ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra Q,
      ∀ (A : so κ ℂ) (C : Matrix κ κ ℂ), (A : Matrix κ κ ℂ) * P = P * C ↔
        (f A : Matrix κ κ ℂ) = C := by
  let Q₀ : Matrix κ κ ℂ := 1
  let f := skewAdjointMatricesLieSubalgebraEquiv Q₀ P hP
  let L₀ := skewAdjointMatricesLieSubalgebra (Pᵀ * Q₀ * P)
  let L₁ := skewAdjointMatricesLieSubalgebra Q
  have hg : Pᵀ * Q₀ * P = Q := (congrArg (· * P) (mul_one Pᵀ)).trans hGram
  have hl : (L₀ : Set (Matrix κ κ ℂ)) = L₁ :=
    congrArg (fun A ↦ (skewAdjointMatricesLieSubalgebra A : Set (Matrix κ κ ℂ))) hg
  let Aso := skewAdjointMatricesLieSubalgebra Q₀
  have hF : ∃ F : Aso ≃ₗ⁅ℂ⁆ L₁, ∀ (A : Aso) (C : Matrix κ κ ℂ),
      (A : Matrix κ κ ℂ) * P = P * C ↔ (F A : Matrix κ κ ℂ) = C := by
    refine ⟨f.trans (LieEquiv.ofEq L₀ L₁ hl), fun A C ↦ ?_⟩
    rw [LieEquiv.trans_apply, LieEquiv.ofEq_apply]
    change (A : Matrix κ κ ℂ) * P = P * C ↔ (f A : Matrix κ κ ℂ) = C
    rw [skewAdjointMatricesLieSubalgebraEquiv_apply Q₀ P hP A, mul_assoc]
    let : Invertible P := hP
    exact (Matrix.inv_mul_eq_iff_eq_mul_of_invertible P _ _).symm
  exact hF

/-- Isotropic coordinates identify the even-dimensional compact orthogonal
complex Lie algebra with the algebra of the paired form, and simultaneously
diagonalize the imaginary rotation directions.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem exists_orthogonalIsotropicEvenLieEquiv :
    ∃ f : so J ℂ ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra
          (orthogonalPairingMatrix (orthogonalEvenOpposite (ι := ι))),
      ∀ (s : ι → ℂ) (A : so J ℂ),
        (A : Matrix J J ℂ) = Complex.I • orthogonalEvenPlane s →
          (f A : Matrix J J ℂ) = orthogonalOppositeDiagonal s := by
  obtain ⟨f, hf⟩ := exists_lieEquiv_of_gram
    (orthogonalIsotropicChange (ι := ι)) _ invertibleOrthogonalIsotropicChange orthogonalIsotropicChange_gram
  refine ⟨f, fun s A hA ↦ (hf A _).mp ?_⟩
  exact (congrArg (· * orthogonalIsotropicChange) hA).trans (imaginaryPlane_mul_change s)

/-- Isotropic coordinates give the corresponding diagonalization in odd
dimension, with weight zero on the remaining coordinate.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem exists_orthogonalIsotropicOddLieEquiv :
    ∃ f : so (Unit ⊕ J) ℂ ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra
          (orthogonalPairingMatrix (orthogonalOddOpposite (ι := ι))),
      ∀ (s : ι → ℂ) (A : so (Unit ⊕ J) ℂ),
        (A : Matrix (Unit ⊕ J) (Unit ⊕ J) ℂ) =
            Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 (Complex.I • orthogonalEvenPlane s) →
          (f A : Matrix (Unit ⊕ J) (Unit ⊕ J) ℂ) =
            Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 (orthogonalOppositeDiagonal s) := by
  obtain ⟨f, hf⟩ := exists_lieEquiv_of_gram
    (oddIsotropicChange (ι := ι)) _ invertibleOddIsotropicChange oddIsotropicChange_gram
  refine ⟨f, fun s A hA ↦ (hf A _).mp ?_⟩
  exact (congrArg (· * oddIsotropicChange) hA).trans (oddPlane_mul_change s)

section Block

omit [Fintype ι] [DecidableEq ι] in
private def evenBlockHeight (r : ι → ℝ) : J → ℝ := Sum.elim (fun i ↦ -r i) r

omit [Fintype ι] [DecidableEq ι] in
private def evenBlockScale (r : ι → ℝ) (t : ℝ) : J → ℂ :=
  Sum.elim (fun i ↦ if t < |r i| then 2 else -1)
    (fun i ↦ if t < |r i| then (2 : ℂ)⁻¹ else -1)

omit [Fintype ι] [DecidableEq ι] in
private def evenBlockSigns (r : ι → ℝ) (t : ℝ) : J → ℂ :=
  Sum.elim (fun i ↦ if t < |r i| then 1 else -1) (fun _ ↦ -1)

local notation "op" => (orthogonalEvenOpposite (ι := ι))
local notation "op₁" => (orthogonalOddOpposite (ι := ι))
local notation "D[" r "," t "]" => orthogonalPairingMonomialMatrix
  (orthogonalPairingBlockExchange op (evenBlockHeight r) t) (evenBlockScale r t)

omit [Fintype ι] [DecidableEq ι] in
private theorem evenBlockScale_spec (r : ι → ℝ) (t : ℝ) :
    let h := evenBlockHeight r
    let s := evenBlockScale r t
    let σ := orthogonalPairingBlockExchange op h t
    (∀ i, s (σ i) * s i = 1) ∧ (∀ i, s (op i) = s (σ i)) ∧
      (∀ i, |h i| ≤ t → s i = -1) := by
  intro h s σ
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i) <;> by_cases hi : t < |r i| <;>
      norm_num [h, s, σ, evenBlockHeight, evenBlockScale, orthogonalPairingBlockExchange,
        orthogonalEvenOpposite, hi]
  · rintro (i | i) <;> by_cases hi : t < |r i| <;>
      simp [h, s, σ, evenBlockHeight, evenBlockScale, orthogonalPairingBlockExchange,
        orthogonalEvenOpposite, hi]
  · rintro (i | i) hi <;>
      simp [h, evenBlockHeight] at hi <;>
      simp [s, evenBlockScale, not_lt_of_ge hi]

private theorem evenBlockSigns_mul_change (r : ι → ℝ) (t : ℝ) :
    Matrix.diagonal (evenBlockSigns r t) * orthogonalIsotropicChange =
      orthogonalIsotropicChange * D[r,t] := by
  ext (i | i) (j | j) <;>
    rw [Matrix.diagonal_mul, mul_orthogonalPairingMonomialMatrix_apply] <;>
    by_cases he : i = j <;> by_cases hj : t < |r j| <;>
    simp [orthogonalIsotropicChange, evenBlockSigns, orthogonalPairingBlockExchange,
      evenBlockHeight, evenBlockScale, orthogonalEvenOpposite, he, hj, div_eq_mul_inv]

private theorem commute_iff_of_isotropic_change {T : Type*} [Fintype T] [DecidableEq T]
    (P : Matrix T T ℂ) [Invertible P] (A B S D : Matrix T T ℂ)
    (hA : A * P = P * B) (hS : S * P = P * D) : Commute A S ↔ Commute B D := by
  have hAS : (A * S) * P = P * (B * D) := by
    rw [mul_assoc A S P, hS, ← mul_assoc A P D, hA, mul_assoc]
  have hSA : (S * A) * P = P * (D * B) := by
    rw [mul_assoc S A P, hA, ← mul_assoc S P B, hS, mul_assoc]
  constructor
  · intro he
    exact (Matrix.mul_right_inj_of_invertible (A := P)).mp
      (hAS.symm.trans ((congrArg (· * P) he.eq).trans hSA))
  · intro he
    exact (Matrix.mul_left_inj_of_invertible (A := P)).mp
      (hAS.trans ((congrArg (P * ·) he.eq).trans hSA.symm))

/-- The even block equivalence and its plane diagonalization are induced
by the actual paired change of basis.

Blueprint: unitary_shimura.type_a_even_block_matrix_lie_equiv
-/
theorem exists_orthogonalIsotropicEvenBlockMatrixLieEquiv (r : ι → ℝ) (t : ℝ) :
    let h := Sum.elim (fun i ↦ -r i) r
    let S := Matrix.diagonal (Sum.elim (fun i ↦ if t < |r i| then (1 : ℂ) else -1) (fun _ ↦ -1))
    ∃ (f : so J ℂ ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix op))
      (C : LieSubalgebra ℂ (skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix op))),
      (∀ A : so J ℂ, (A : Matrix J J ℂ) * orthogonalIsotropicChange =
        orthogonalIsotropicChange * (f A : Matrix J J ℂ)) ∧
      (∀ A : so J ℂ, Commute (A : Matrix J J ℂ) S ↔ f A ∈ C) ∧
      C.toSubmodule ⊔ (orthogonalPairingBorel op h).toSubmodule = ⊤ ∧
      ∀ (s : ι → ℂ) (A : so J ℂ),
        (A : Matrix J J ℂ) = Complex.I • orthogonalEvenPlane s →
          (f A : Matrix J J ℂ) = orthogonalOppositeDiagonal s := by
  intro h S
  let P := orthogonalIsotropicChange (ι := ι)
  let : Invertible P := invertibleOrthogonalIsotropicChange
  obtain ⟨f, hf⟩ := exists_lieEquiv_of_gram P _ inferInstance orthogonalIsotropicChange_gram
  refine ⟨f, orthogonalPairingMatrixCentralizer op D[r,t], fun A ↦ (hf A _).mpr rfl,
    fun A ↦ ?_, ?_, fun s A hA ↦ ?_⟩
  · exact commute_iff_of_isotropic_change P _ _ S D[r,t] ((hf A _).mpr rfl)
      (evenBlockSigns_mul_change r t)
  · obtain ⟨hs, hso, hs₀⟩ := evenBlockScale_spec r t
    exact orthogonalPairingMatrixCentralizer_sup_borel op orthogonalEvenOpposite_involutive
      (evenBlockHeight r) (by rintro (i | i) <;> simp [evenBlockHeight, orthogonalEvenOpposite])
      t (evenBlockScale r t) hs hso hs₀
  · exact (hf A _).mp ((congrArg (· * P) hA).trans (imaginaryPlane_mul_change s))

/-- In even dimension the standard block centralizer is carried to the
monomial centralizer by the same isotropic equivalence that diagonalizes
the imaginary plane generators.

Blueprint: unitary_shimura.type_a_orthogonal_block_borel
-/
theorem exists_orthogonalIsotropicEvenBlockLieEquiv (r : ι → ℝ) (t : ℝ) :
    let h := Sum.elim (fun i ↦ -r i) r
    let S := Matrix.diagonal (Sum.elim (fun i ↦ if t < |r i| then (1 : ℂ) else -1) (fun _ ↦ -1))
    ∃ (f : so J ℂ ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix op))
      (C : LieSubalgebra ℂ (skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix op))),
      (∀ A : so J ℂ, Commute (A : Matrix J J ℂ) S ↔ f A ∈ C) ∧
      C.toSubmodule ⊔ (orthogonalPairingBorel op h).toSubmodule = ⊤ ∧
      ∀ (s : ι → ℂ) (A : so J ℂ),
        (A : Matrix J J ℂ) = Complex.I • orthogonalEvenPlane s →
          (f A : Matrix J J ℂ) = orthogonalOppositeDiagonal s := by
  obtain ⟨f, C, _, hf, hC, hdiag⟩ := exists_orthogonalIsotropicEvenBlockMatrixLieEquiv r t
  exact ⟨f, C, hf, hC, hdiag⟩

/-- In odd dimension the unpaired coordinate has sign $-1$ and height
zero. The standard block centralizer has the same paired description.

Blueprint: unitary_shimura.type_a_orthogonal_block_borel
-/
theorem exists_orthogonalIsotropicOddBlockLieEquiv (r : ι → ℝ) (t : ℝ) :
    let h : J₁ → ℝ := Sum.elim (fun _ ↦ 0) (Sum.elim (fun i ↦ -r i) r)
    let S : Matrix J₁ J₁ ℂ := Matrix.fromBlocks (-1 : Matrix Unit Unit ℂ) 0 0
      (Matrix.diagonal (Sum.elim (fun i ↦ if t < |r i| then (1 : ℂ) else -1) (fun _ ↦ -1)))
    ∃ (f : so J₁ ℂ ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix op₁))
      (C : LieSubalgebra ℂ (skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix op₁))),
      (∀ A : so J₁ ℂ, Commute (A : Matrix J₁ J₁ ℂ) S ↔ f A ∈ C) ∧
      C.toSubmodule ⊔ (orthogonalPairingBorel op₁ h).toSubmodule = ⊤ ∧
      ∀ (s : ι → ℂ) (A : so J₁ ℂ),
        (A : Matrix J₁ J₁ ℂ) =
            Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 (Complex.I • orthogonalEvenPlane s) →
          (f A : Matrix J₁ J₁ ℂ) =
            Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 (orthogonalOppositeDiagonal s) := by
  intro h S
  let h' : J₁ → ℝ := Sum.elim (fun _ ↦ 0) (evenBlockHeight r)
  let s : J₁ → ℂ := Sum.elim (fun _ ↦ -1) (evenBlockScale r t)
  let σ := orthogonalPairingBlockExchange op₁ h' t
  let D := orthogonalPairingMonomialMatrix σ s
  have hσ₀ (u : Unit) : σ (.inl u) = .inl u := by
    simp [σ, h', orthogonalPairingBlockExchange, orthogonalOddOpposite]
  have hσ₁ (i : J) : σ (.inr i) = .inr (orthogonalPairingBlockExchange op (evenBlockHeight r) t i) := by
    by_cases hi : t < |evenBlockHeight r i| <;>
      simp [σ, h', orthogonalPairingBlockExchange, orthogonalOddOpposite, hi]
  have hD : D = Matrix.fromBlocks (-1 : Matrix Unit Unit ℂ) 0 0 D[r,t] := by
    ext (i | i) (j | j)
    · cases i
      cases j
      simp [D, s, orthogonalPairingMonomialMatrix, hσ₀]
    · simp [D, orthogonalPairingMonomialMatrix, hσ₁]
    · simp [D, orthogonalPairingMonomialMatrix, hσ₀]
    · simp [D, s, orthogonalPairingMonomialMatrix, hσ₁]
  let P := oddIsotropicChange (ι := ι)
  let : Invertible P := invertibleOddIsotropicChange
  have hSP : S * P = P * D := by
    change Matrix.fromBlocks (-1 : Matrix Unit Unit ℂ) 0 0 (Matrix.diagonal (evenBlockSigns r t)) *
      Matrix.fromBlocks 1 0 0 orthogonalIsotropicChange =
        Matrix.fromBlocks 1 0 0 orthogonalIsotropicChange * D
    rw [hD, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [evenBlockSigns_mul_change r t]
  obtain ⟨f, hf⟩ := exists_lieEquiv_of_gram P _ inferInstance oddIsotropicChange_gram
  refine ⟨f, orthogonalPairingMatrixCentralizer op₁ D, fun A ↦ ?_, ?_, fun u A hA ↦ ?_⟩
  · exact commute_iff_of_isotropic_change P _ _ S D ((hf A _).mpr rfl) hSP
  · obtain ⟨hs, hso, hs₀⟩ := evenBlockScale_spec r t
    have hh (i : J₁) : h' (op₁ i) = -h' i := by
      rcases i with u | (j | j) <;>
        simp [h', evenBlockHeight, orthogonalOddOpposite, orthogonalEvenOpposite]
    refine orthogonalPairingMatrixCentralizer_sup_borel op₁ orthogonalOddOpposite_involutive
      h' hh t s ?_ ?_ ?_
    · rintro (i | i)
      · change s (σ (.inl i)) * s (.inl i) = 1
        simp [hσ₀, s]
      · change s (σ (.inr i)) * s (.inr i) = 1
        rw [hσ₁]
        exact hs i
    · rintro (i | i)
      · change s (op₁ (.inl i)) = s (σ (.inl i))
        rw [hσ₀]
        rfl
      · change s (op₁ (.inr i)) = s (σ (.inr i))
        rw [hσ₁]
        exact hso i
    · rintro (i | i) hi
      · rfl
      · exact hs₀ i hi
  · exact (hf A _).mp ((congrArg (· * P) hA).trans (oddPlane_mul_change u))

end Block

end Langlands.RealCoveringGroups

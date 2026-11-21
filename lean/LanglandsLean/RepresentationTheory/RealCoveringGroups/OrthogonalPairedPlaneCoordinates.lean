import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicCoordinates

/-! # The paired-plane comparisons in even and odd orthogonal dimension

The home node is `unitary_shimura.orthogonal_isotropic_root_spaces`.
-/

noncomputable section

open Matrix Module LieAlgebra.Orthogonal

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "J" => κ ⊕ κ
local notation "J₁" => Unit ⊕ (κ ⊕ κ)

private theorem mem_so_imaginary_skewSingle {T : Type*} [Fintype T] [DecidableEq T] (a b : T) :
    (Complex.I • (Matrix.single a b (1 : ℂ) - Matrix.single b a 1)) ∈ so T ℂ := by
  rw [mem_so]
  rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single,
    ← smul_neg, neg_sub]

private theorem exists_isotropic_pair_coefficients {U : Type*} [AddCommGroup U] [Module ℂ U]
    (x y v : U)
    (hv : v = y + Complex.I • x ∨ v = (2 : ℂ)⁻¹ • (y - Complex.I • x)) :
    ∃ a c : ℂ, c * c = -1 ∧ v = a • (x + c • y) := by
  rcases hv with rfl | rfl
  · refine ⟨Complex.I, -Complex.I, by rw [neg_mul_neg, Complex.I_mul_I], ?_⟩
    rw [smul_add, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, add_comm]
  · refine ⟨(2 : ℂ)⁻¹ * -Complex.I, Complex.I, Complex.I_mul_I, ?_⟩
    rw [mul_smul, smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
      neg_smul, sub_eq_add_neg, add_comm y]

private theorem evenDiagonal_single (i : κ) :
    orthogonalOppositeDiagonal (Pi.single i 1) =
      (orthogonalPairingRootVector orthogonalEvenOpposite orthogonalEvenOpposite_involutive
        (.inr i) (.inr i) : Matrix J J ℂ) := by
  rw [orthogonalPairingRootVector_eq_diagonal]
  ext (a | a) (d | d) <;> by_cases he : a = d <;> by_cases hi : a = i <;>
    simp [orthogonalOppositeDiagonal, orthogonalEvenOpposite, Matrix.diagonal_apply, Pi.single_apply,
      he, hi]

private theorem oddDiagonal_single (i : κ) :
    Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 (orthogonalOppositeDiagonal (Pi.single i 1)) =
      (orthogonalPairingRootVector orthogonalOddOpposite orthogonalOddOpposite_involutive
        (.inr (.inr i)) (.inr (.inr i)) : Matrix J₁ J₁ ℂ) := by
  rw [orthogonalPairingRootVector_eq_diagonal]
  ext (a | a) (d | d)
  · simp [orthogonalOddOpposite]
  · simp [orthogonalOddOpposite]
  · simp [orthogonalOddOpposite]
  · cases a <;> cases d <;> simp [orthogonalOppositeDiagonal, orthogonalOddOpposite,
      orthogonalEvenOpposite, Matrix.diagonal_apply, Pi.single_apply]

omit [Fintype κ] in
private theorem oddPlane_single (i : κ) :
    Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 (Complex.I • orthogonalEvenPlane (Pi.single i 1)) =
      Complex.I • (Matrix.single (.inr (.inl i) : J₁) (.inr (.inr i)) (1 : ℂ) -
        Matrix.single (.inr (.inr i)) (.inr (.inl i)) 1) := by
  rw [orthogonalEvenPlane_single]
  ext (a | a) (d | d) <;> simp [Matrix.single_apply, Matrix.smul_apply, Matrix.sub_apply]

/-- With the second coordinate of each even pair as the positive
coordinate, the isotropic comparison identifies the imaginary rotation
differential and the paired diagonal operator, including its defining
eigenvectors.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem exists_orthogonalEvenPairedPlaneCoordinates_with_matrix :
    let p : κ ↪ J := ⟨Sum.inr, Sum.inr_injective⟩
    let q : κ → J := Sum.inl
    let R (i : κ) := orthogonalPairingRootVector orthogonalEvenOpposite
      orthogonalEvenOpposite_involutive (p i) (p i)
    ∃ (F : so J ℂ ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra
          (orthogonalPairingMatrix orthogonalEvenOpposite)) (b : Basis J ℂ (J → ℂ)),
      (∀ A : so J ℂ, (A : Matrix J J ℂ) * orthogonalIsotropicChange =
        orthogonalIsotropicChange * (F A : Matrix J J ℂ)) ∧
      (∀ i, (F.symm (R i) : Matrix J J ℂ) =
        Complex.I • (Matrix.single (q i) (p i) 1 - Matrix.single (p i) (q i) 1)) ∧
      (∀ i x, (x = p i ∨ x = q i) → ∃ a c : ℂ, c * c = -1 ∧
        b x = a • (Pi.basisFun ℂ J (p i) + c • Pi.basisFun ℂ J (q i))) ∧
      ∀ i x, (F.symm (R i) : Matrix J J ℂ).toLin' (b x) =
        (((if x = p i then (1 : ℤ) else 0) - (if x = q i then 1 else 0) : ℤ) : ℂ) • b x := by
  classical
  intro p q R
  obtain ⟨F, _, hmatrix, _, _, hF⟩ :=
    exists_orthogonalIsotropicEvenBlockMatrixLieEquiv (ι := κ) (fun _ ↦ 0) 0
  obtain ⟨b, hbq, hbp, hb⟩ := exists_orthogonalIsotropicEvenBasis (ι := κ)
  have hX (i : κ) : (F.symm (R i) : Matrix J J ℂ) =
      Complex.I • orthogonalEvenPlane (Pi.single i 1) := by
    let X : so J ℂ := ⟨_, mem_so_imaginary_skewSingle (q i) (p i)⟩
    have hval : (X : Matrix J J ℂ) = Complex.I • orthogonalEvenPlane (Pi.single i 1) := by
      rw [orthogonalEvenPlane_single]
      rfl
    have hFX : F X = R i := Subtype.ext
      ((hF (Pi.single i 1) X hval).trans (evenDiagonal_single i))
    rw [← hFX, F.symm_apply_apply, hval]
  refine ⟨F, b, hmatrix, fun i ↦ (hX i).trans (by rw [orthogonalEvenPlane_single]; rfl), ?_, ?_⟩
  · intro i x hx
    apply exists_isotropic_pair_coefficients
    rcases hx with rfl | rfl
    · exact Or.inr (hbp i)
    · exact Or.inl (hbq i)
  · intro i x
    rw [hX]
    have he := hb (Pi.single i 1) x
    cases x with
    | inl j =>
      by_cases hij : j = i <;> simpa [p, q, Pi.single_apply, hij] using he
    | inr j =>
      by_cases hij : j = i <;> simpa [p, q, Pi.single_apply, hij] using he

/-- The even paired planes give the diagonal rotation operators and
their eigenvectors.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem exists_orthogonalEvenPairedPlaneCoordinates :
    let p : κ ↪ J := ⟨Sum.inr, Sum.inr_injective⟩
    let q : κ → J := Sum.inl
    let R (i : κ) := orthogonalPairingRootVector orthogonalEvenOpposite
      orthogonalEvenOpposite_involutive (p i) (p i)
    ∃ (F : so J ℂ ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra
          (orthogonalPairingMatrix orthogonalEvenOpposite)) (b : Basis J ℂ (J → ℂ)),
      (∀ i, (F.symm (R i) : Matrix J J ℂ) =
        Complex.I • (Matrix.single (q i) (p i) 1 - Matrix.single (p i) (q i) 1)) ∧
      (∀ i x, (x = p i ∨ x = q i) → ∃ a c : ℂ, c * c = -1 ∧
        b x = a • (Pi.basisFun ℂ J (p i) + c • Pi.basisFun ℂ J (q i))) ∧
      ∀ i x, (F.symm (R i) : Matrix J J ℂ).toLin' (b x) =
        (((if x = p i then (1 : ℤ) else 0) - (if x = q i then 1 else 0) : ℤ) : ℂ) • b x := by
  intro p q R
  obtain ⟨F, b, _, hF, hb, hd⟩ := exists_orthogonalEvenPairedPlaneCoordinates_with_matrix (κ := κ)
  exact ⟨F, b, hF, hb, hd⟩

/-- The odd comparison of paired-plane generators has an additional
coordinate of weight zero.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem exists_orthogonalOddPairedPlaneCoordinates :
    let p : κ ↪ J₁ := ⟨fun i ↦ .inr (.inr i), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩
    let q : κ → J₁ := fun i ↦ .inr (.inl i)
    let R (i : κ) := orthogonalPairingRootVector orthogonalOddOpposite
      orthogonalOddOpposite_involutive (p i) (p i)
    ∃ (F : so J₁ ℂ ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra
          (orthogonalPairingMatrix orthogonalOddOpposite)) (b : Basis J₁ ℂ (J₁ → ℂ)),
      (∀ i, (F.symm (R i) : Matrix J₁ J₁ ℂ) =
        Complex.I • (Matrix.single (q i) (p i) 1 - Matrix.single (p i) (q i) 1)) ∧
      (∀ i x, (x = p i ∨ x = q i) → ∃ a c : ℂ, c * c = -1 ∧
        b x = a • (Pi.basisFun ℂ J₁ (p i) + c • Pi.basisFun ℂ J₁ (q i))) ∧
      ∀ i x, (F.symm (R i) : Matrix J₁ J₁ ℂ).toLin' (b x) =
        (((if x = p i then (1 : ℤ) else 0) - (if x = q i then 1 else 0) : ℤ) : ℂ) • b x := by
  classical
  intro p q R
  obtain ⟨F, hF⟩ := exists_orthogonalIsotropicOddLieEquiv (ι := κ)
  obtain ⟨b, hbq, hbp, hb⟩ := exists_orthogonalIsotropicOddBasis (ι := κ)
  have hX (i : κ) : (F.symm (R i) : Matrix J₁ J₁ ℂ) =
      Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 (Complex.I • orthogonalEvenPlane (Pi.single i 1)) := by
    let X : so J₁ ℂ := ⟨_, mem_so_imaginary_skewSingle (q i) (p i)⟩
    have hval : (X : Matrix J₁ J₁ ℂ) = _ := (oddPlane_single i).symm
    have hFX : F X = R i := Subtype.ext
      ((hF (Pi.single i 1) X hval).trans (oddDiagonal_single i))
    rw [← hFX, F.symm_apply_apply, hval]
  refine ⟨F, b, fun i ↦ (hX i).trans (oddPlane_single i), ?_, ?_⟩
  · intro i x hx
    apply exists_isotropic_pair_coefficients
    rcases hx with rfl | rfl
    · exact Or.inr (hbp i)
    · exact Or.inl (hbq i)
  · intro i x
    rw [hX]
    have he := hb (Pi.single i 1) x
    have hpi : p i = Sum.inr (Sum.inr i) := rfl
    rcases x with z | (j | j)
    · simpa [hpi, q] using he
    · by_cases hij : j = i <;> simpa [hpi, q, Pi.single_apply, hij] using he
    · by_cases hij : j = i <;> simpa [hpi, q, Pi.single_apply, hij] using he

end Langlands.RealCoveringGroups

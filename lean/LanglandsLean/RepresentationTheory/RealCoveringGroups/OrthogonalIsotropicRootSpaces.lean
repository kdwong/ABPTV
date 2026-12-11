import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightLowering
import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Orthogonal root spaces in isotropic coordinates -/

noncomputable section

open Matrix Module
open scoped BigOperators

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℂ

/-- The bilinear form that pairs each basis vector with its opposite.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
def orthogonalPairingMatrix (opp : J → J) : M :=
  Matrix.of fun i j ↦ if opp i = j then 1 else 0

local notation "L[" opp "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)

section Entries

variable (opp : J → J) (hopp : Function.Involutive opp)

include hopp in
private theorem transpose_mul_pairing_apply (X : M) (i j : J) :
    (Xᵀ * orthogonalPairingMatrix opp) i j = X (opp j) i := by
  have he (k : J) : opp k = j ↔ k = opp j := by
    constructor
    · intro h
      rw [← h, hopp]
    · intro h
      rw [h, hopp]
  simp [Matrix.mul_apply, orthogonalPairingMatrix, he, mul_ite]

private theorem pairing_mul_apply (X : M) (i j : J) :
    (orthogonalPairingMatrix opp * X) i j = X (opp i) j := by
  simp [Matrix.mul_apply, orthogonalPairingMatrix, ite_mul]

include hopp in
/-- The orthogonal Lie algebra in the paired coordinates is described by
the entrywise skew-adjoint equations.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem mem_orthogonalPairingLieAlgebra_iff (X : M) :
    X ∈ L[opp] ↔ ∀ i j, X (opp j) (opp i) = -X i j := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change Xᵀ * orthogonalPairingMatrix opp = orthogonalPairingMatrix opp * (-X) ↔ _
  constructor
  · intro h i j
    have he := congrArg (fun Y : M ↦ Y (opp i) j) h
    simpa only [transpose_mul_pairing_apply opp hopp, pairing_mul_apply, hopp i, Matrix.neg_apply]
      using he
  · intro h
    ext i j
    simpa only [transpose_mul_pairing_apply opp hopp, pairing_mul_apply, hopp i, Matrix.neg_apply]
      using h (opp i) j

private def pairedMatrixUnit (i j : J) : M :=
  Matrix.single i j 1 - Matrix.single (opp j) (opp i) 1

include hopp in
private theorem pairedMatrixUnit_mem (i j : J) : pairedMatrixUnit opp i j ∈ L[opp] := by
  rw [mem_orthogonalPairingLieAlgebra_iff opp hopp]
  intro a b
  change (Matrix.single i j (1 : ℂ)) (opp b) (opp a) -
    (Matrix.single (opp j) (opp i) (1 : ℂ)) (opp b) (opp a) =
      -((Matrix.single i j (1 : ℂ)) a b - (Matrix.single (opp j) (opp i) (1 : ℂ)) a b)
  have he (u v : J) : u = opp v ↔ opp u = v := by
    constructor
    · rintro rfl
      exact hopp v
    · intro h
      rw [← h, hopp]
  simp only [Matrix.single, Matrix.of_apply, he i b, he j a, hopp.injective.eq_iff, neg_sub,
    and_comm]

/-- The skew difference of a matrix unit and its paired transpose.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
def orthogonalPairingRootVector (i j : J) : L[opp] :=
  ⟨pairedMatrixUnit opp i j, pairedMatrixUnit_mem opp hopp i j⟩

include hopp in
/-- A diagonal whose paired entries are negatives lies in the paired
orthogonal Lie algebra.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
def orthogonalPairingDiagonal (h : J → ℂ) (hh : ∀ i, h (opp i) = -h i) : L[opp] :=
  ⟨Matrix.diagonal h, (mem_orthogonalPairingLieAlgebra_iff opp hopp _).mpr (by
    intro i j
    by_cases hij : i = j
    · subst j
      simpa only [Matrix.diagonal_apply_eq] using hh i
    · rw [Matrix.diagonal_apply_ne _ (hopp.injective.ne (Ne.symm hij)),
        Matrix.diagonal_apply_ne _ hij, neg_zero])⟩

private theorem diagonal_bracket_entry (h : J → ℂ) (A : M) (i j : J) :
    ⁅Matrix.diagonal h, A⁆ i j = (h i - h j) * A i j := by
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- The commutator of a diagonal matrix with an arbitrary matrix unit. -/
theorem matrixDiagonal_lie_single {𝕜 : Type*} [CommRing 𝕜]
    (a : J → 𝕜) (i j : J) (c : 𝕜) :
    ⁅Matrix.diagonal a, Matrix.single i j c⁆ =
      (a i - a j) • Matrix.single i j c := by
  ext k l
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  split_ifs <;> simp_all <;> ring

/-- The adjoint diagonal weight of a paired matrix unit is the difference
of the two corresponding coordinate weights.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem lie_orthogonalPairingDiagonal_rootVector
    (h : J → ℂ) (hh : ∀ i, h (opp i) = -h i) (i j : J) :
    ⁅orthogonalPairingDiagonal opp hopp h hh, orthogonalPairingRootVector opp hopp i j⁆ =
      (h i - h j) • orthogonalPairingRootVector opp hopp i j := by
  apply Subtype.ext
  change ⁅Matrix.diagonal h, pairedMatrixUnit opp i j⁆ = (h i - h j) • pairedMatrixUnit opp i j
  rw [pairedMatrixUnit, lie_sub, matrixDiagonal_lie_single, matrixDiagonal_lie_single, hh, hh,
    neg_sub_neg, smul_sub]

/-- The paired matrix unit vanishes on the two coordinates paired with one another. -/
@[simp] theorem orthogonalPairingRootVector_opp_right_eq_zero (j : J) :
    orthogonalPairingRootVector opp hopp (opp j) j = 0 := by
  apply Subtype.ext
  simp [orthogonalPairingRootVector, pairedMatrixUnit, hopp j]

theorem orthogonalPairingRootVector_opp_eq_neg (i j : J) :
    orthogonalPairingRootVector opp hopp (opp j) (opp i) =
      -orthogonalPairingRootVector opp hopp i j := by
  apply Subtype.ext
  change pairedMatrixUnit opp (opp j) (opp i) = -pairedMatrixUnit opp i j
  rw [pairedMatrixUnit, pairedMatrixUnit, hopp, hopp, neg_sub]

theorem orthogonalPairingRootVector_eq_diagonal (i : J) :
    (orthogonalPairingRootVector opp hopp i i : M) =
      Matrix.diagonal (fun j ↦ (if j = i then (1 : ℂ) else 0) -
        (if j = opp i then 1 else 0)) := by
  ext a b
  change pairedMatrixUnit opp i i a b = _
  by_cases h : a = b
  · subst b
    simp [pairedMatrixUnit, Matrix.single_apply, eq_comm]
  · have hzero (j : J) : (Matrix.single j j (1 : ℂ)) a b = 0 := by
      rw [Matrix.single_apply]
      split_ifs with hj
      · exact (h (hj.1.symm.trans hj.2)).elim
      · rfl
    rw [Matrix.diagonal_apply_ne _ h]
    change (Matrix.single i i (1 : ℂ)) a b -
      (Matrix.single (opp i) (opp i) (1 : ℂ)) a b = 0
    rw [hzero, hzero, sub_zero]

/-- Every paired skew-adjoint matrix is a linear combination of the paired
matrix units, with coefficients equal to one half of its entries.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem orthogonalPairing_eq_sum_rootVectors (A : L[opp]) :
    A = (2 : ℂ)⁻¹ • ∑ i, ∑ j, (A : M) i j • orthogonalPairingRootVector opp hopp i j := by
  have ha := (mem_orthogonalPairingLieAlgebra_iff opp hopp (A : M)).mp A.property
  have he (i j : J) : opp i = j ↔ i = opp j := by
    constructor
    · intro h
      rw [← h, hopp]
    · intro h
      rw [h, hopp]
  apply Subtype.ext
  let F : L[opp] →ₗ[ℂ] M := (L[opp]).toSubmodule.subtype
  change F A = F ((2 : ℂ)⁻¹ • ∑ i, ∑ j, (A : M) i j •
    orthogonalPairingRootVector opp hopp i j)
  simp only [map_smul, map_sum]
  ext p q
  change (A : M) p q = ((2 : ℂ)⁻¹ •
    ∑ i, ∑ j, (A : M) i j • (pairedMatrixUnit opp i j)) p q
  have hsum (a b : J) (f : J → J → ℂ) :
      (∑ i, ∑ j, if i = a ∧ j = b then f i j else 0) = f a b := by
    have hs (i : J) :
        (∑ j, if i = a ∧ j = b then f i j else 0) = if i = a then f i b else 0 := by
      by_cases hi : i = a <;> simp [hi]
    simp only [hs, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Matrix.smul_apply, Matrix.sum_apply, pairedMatrixUnit,
    Matrix.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Matrix.single_apply,
    mul_ite, mul_zero, mul_one]
  rw [hsum p q (fun i j ↦ (A : M) i j)]
  have hs : (∑ i, ∑ j, if opp j = p ∧ opp i = q then (A : M) i j else 0) =
      (A : M) (opp q) (opp p) := by
    simpa only [he, and_comm] using (hsum (opp q) (opp p) (fun i j ↦ (A : M) i j))
  rw [hs, ha]
  ring

/-- A linear map that vanishes on the positive paired matrix units
vanishes on all positive adjoint eigenspaces of the real diagonal.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem orthogonalPairing_positive_eigenspace_le_ker
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i) (f : L[opp] →ₗ[ℂ] W)
    (hf : ∀ i j, h j < h i → f (orthogonalPairingRootVector opp hopp i j) = 0)
    (α : ℂ) (hα : 0 < α.re) :
    let H := orthogonalPairingDiagonal opp hopp (fun i ↦ (h i : ℂ)) (by
      intro i
      rw [hh, Complex.ofReal_neg])
    (LieModule.toEnd ℂ L[opp] L[opp] H).eigenspace α ≤ LinearMap.ker f := by
  intro H X hX
  have hb := congrArg (fun A : L[opp] ↦ (A : M))
    (Module.End.mem_eigenspace_iff.mp hX)
  change ⁅Matrix.diagonal (fun i ↦ (h i : ℂ)), (X : M)⁆ = α • (X : M) at hb
  have hzero (i j : J) (hij : ¬ h j < h i) : (X : M) i j = 0 := by
    have he := congrArg (fun A : M ↦ A i j) hb
    change ⁅Matrix.diagonal (fun i ↦ (h i : ℂ)), (X : M)⁆ i j =
      (α • (X : M)) i j at he
    rw [diagonal_bracket_entry, Matrix.smul_apply, smul_eq_mul] at he
    by_contra hn
    have ha := congrArg Complex.re (mul_right_cancel₀ hn he)
    simp only [Complex.sub_re, Complex.ofReal_re] at ha
    exact hij (sub_pos.mp (ha ▸ hα))
  apply LinearMap.mem_ker.mpr
  rw [orthogonalPairing_eq_sum_rootVectors opp hopp X, map_smul, map_sum]
  suffices (∑ i, f (∑ j, (X : M) i j • orthogonalPairingRootVector opp hopp i j)) = 0 by
    rw [this, smul_zero]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul]
  by_cases hij : h j < h i
  · rw [hf i j hij, smul_zero]
  · rw [hzero i j hij, zero_smul]

end Entries

section Triangular

variable (opp : J → J)

omit [DecidableEq J] in
private theorem mul_apply_eq_zero_of_support {T : Type*} [LinearOrder T]
    (h : J → T) (A B : M)
    (hA : ∀ i j, h j ≤ h i → A i j = 0)
    (hB : ∀ i j, h j ≤ h i → B i j = 0) (i j : J) (hji : h j ≤ h i) :
    (A * B) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : h k ≤ h i
  · rw [hA _ _ hk, zero_mul]
  · rw [hB _ _ (hji.trans (le_of_lt (lt_of_not_ge hk))), mul_zero]

/-- Matrices supported on pairs (i,j) with h(i)<h(j), for a specified height order. -/
-- Deliberately unmarked: this is the matrix Lie subalgebra whose support
-- is negative for the indicated ordering of coordinates.
def matrixNegativeSupport {T : Type*} [LinearOrder T] (h : J → T) : LieSubalgebra ℂ M where
  carrier := {A | ∀ i j, h j ≤ h i → A i j = 0}
  zero_mem' := by intro i j _; rfl
  add_mem' := by intro A B ha hb i j hij; simp only [Matrix.add_apply, ha i j hij, hb i j hij,
    add_zero]
  smul_mem' := by intro c A ha i j hij; simp only [Matrix.smul_apply, ha i j hij, smul_zero]
  lie_mem' := by
    intro A B ha hb i j hij
    change (A * B - B * A) i j = 0
    rw [Matrix.sub_apply, mul_apply_eq_zero_of_support h _ _ ha hb i j hij,
      mul_apply_eq_zero_of_support h _ _ hb ha i j hij, sub_zero]

/-- The negative-height matrices in the paired orthogonal Lie algebra.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
def orthogonalPairingNegative (h : J → ℝ) : LieSubalgebra ℂ L[opp] :=
  (matrixNegativeSupport h).comap (L[opp]).incl

/-- The nonnegative-height matrices in the paired orthogonal Lie algebra.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
def orthogonalPairingBorel (h : J → ℝ) : LieSubalgebra ℂ L[opp] :=
  (lieSubalgebraOfSubalgebra ℂ M (Matrix.blockTriangularSubalgebra ℂ ℂ
    (fun i ↦ OrderDual.toDual (h i)))).comap (L[opp]).incl

/-- The strictly negative and nonnegative parts of the paired orthogonal
Lie algebra span the entire Lie algebra.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem orthogonalPairingNegative_sup_borel (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i) :
    (orthogonalPairingNegative opp h).toSubmodule ⊔
      (orthogonalPairingBorel opp h).toSubmodule = ⊤ := by
  apply top_unique
  intro A _
  let X : M := Matrix.of fun i j ↦ if h i < h j then (A : M) i j else 0
  have hX : X ∈ L[opp] := by
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
    have hA := A.property
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hA
    ext i j
    have hterm (k : J) :
        (if h k < h i then (A : M) k i else 0) * orthogonalPairingMatrix opp k j =
        if h (opp i) < h j then (A : M) k i * orthogonalPairingMatrix opp k j else 0 := by
      by_cases hk : opp k = j
      · have hk' := hh k
        rw [hk] at hk'
        have hc : h k < h i ↔ h (opp i) < h j := by
          rw [hh]
          constructor <;> intro hlt <;> linarith
        simp only [orthogonalPairingMatrix, Matrix.of_apply, hk, ↓reduceIte, mul_one, hc]
      · simp [orthogonalPairingMatrix, hk]
    have hsum : (Xᵀ * orthogonalPairingMatrix opp) i j =
        if h (opp i) < h j then ((A : M)ᵀ * orthogonalPairingMatrix opp) i j else 0 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, X, Matrix.of_apply]
      simp_rw [hterm]
      split_ifs <;> simp
    rw [hsum, hA, pairing_mul_apply, pairing_mul_apply]
    change (if h (opp i) < h j then -(A : M) (opp i) j else 0) =
      -(if h (opp i) < h j then (A : M) (opp i) j else 0)
    split_ifs <;> simp
  let N : L[opp] := ⟨X, hX⟩
  refine Submodule.mem_sup.mpr ⟨N, ?_, A - N, ?_, by abel⟩
  · intro i j hij
    change (if h i < h j then (A : M) i j else 0) = 0
    rw [if_neg (not_lt_of_ge hij)]
  · intro i j hij
    change h i < h j at hij
    change (A : M) i j - (if h i < h j then (A : M) i j else 0) = 0
    rw [if_pos hij, sub_self]


/-- Each vector in the negative subalgebra belongs to the sum of the
negative adjoint eigenspaces with respect to the chosen diagonal.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem orthogonalPairingNegative_le_iSup_eigenspace
    (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i) :
    let H := orthogonalPairingDiagonal opp hopp (fun i ↦ (h i : ℂ)) (by
      intro i
      rw [hh, Complex.ofReal_neg])
    (orthogonalPairingNegative opp h).toSubmodule ≤
      ⨆ p : {p : J × J // h p.1 < h p.2},
        (LieModule.toEnd ℂ L[opp] L[opp] H).eigenspace (↑(h p.val.1) - ↑(h p.val.2)) := by
  let H := orthogonalPairingDiagonal opp hopp (fun i ↦ (h i : ℂ)) (by
    intro i
    rw [hh, Complex.ofReal_neg])
  let U := ⨆ p : {p : J × J // h p.1 < h p.2},
    (LieModule.toEnd ℂ L[opp] L[opp] H).eigenspace (↑(h p.val.1) - ↑(h p.val.2))
  change (orthogonalPairingNegative opp h).toSubmodule ≤ U
  intro A hA
  have ha : ∀ i j, h j ≤ h i → (A : M) i j = 0 := hA
  have hsum : (2 : ℂ)⁻¹ • ∑ i, ∑ j, (A : M) i j • orthogonalPairingRootVector opp hopp i j ∈ U := by
    apply U.smul_mem
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    by_cases hij : h i < h j
    · apply U.smul_mem
      apply le_iSup (fun p : {p : J × J // h p.1 < h p.2} ↦
        (LieModule.toEnd ℂ L[opp] L[opp] H).eigenspace (↑(h p.val.1) - ↑(h p.val.2))) ⟨(i,j), hij⟩
      apply Module.End.mem_eigenspace_iff.mpr
      exact lie_orthogonalPairingDiagonal_rootVector opp hopp _ _ i j
    · rw [ha i j (le_of_not_gt hij), zero_smul]
      exact U.zero_mem
  rwa [← orthogonalPairing_eq_sum_rootVectors opp hopp A] at hsum

/-- An element of the nonnegative subalgebra is the sum of its diagonal
and its strictly positive adjoint weight components when the diagonal
coordinates used to order the weights are distinct.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem orthogonalPairingBorel_sub_diagonal_le_iSup_eigenspace
    (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i) (hi : Function.Injective h)
    {A : L[opp]} (hA : A ∈ orthogonalPairingBorel opp h) :
    let H := orthogonalPairingDiagonal opp hopp (fun i ↦ (h i : ℂ)) (by
      intro i
      rw [hh, Complex.ofReal_neg])
    let a (i : J) := (A : M) i i
    let ha (i : J) : a (opp i) = -a i :=
      (mem_orthogonalPairingLieAlgebra_iff opp hopp _).mp A.property i i
    A - orthogonalPairingDiagonal opp hopp a ha ∈
      ⨆ p : {p : J × J // h p.2 < h p.1},
        (LieModule.toEnd ℂ L[opp] L[opp] H).eigenspace (↑(h p.val.1) - ↑(h p.val.2)) := by
  let H := orthogonalPairingDiagonal opp hopp (fun i ↦ (h i : ℂ)) (by
    intro i
    rw [hh, Complex.ofReal_neg])
  let a (i : J) := (A : M) i i
  have ha (i : J) : a (opp i) = -a i :=
    (mem_orthogonalPairingLieAlgebra_iff opp hopp _).mp A.property i i
  let X := A - orthogonalPairingDiagonal opp hopp a ha
  let U := ⨆ p : {p : J × J // h p.2 < h p.1},
    (LieModule.toEnd ℂ L[opp] L[opp] H).eigenspace (↑(h p.val.1) - ↑(h p.val.2))
  change X ∈ U
  have hsum : (2 : ℂ)⁻¹ • ∑ i, ∑ j, (X : M) i j • orthogonalPairingRootVector opp hopp i j ∈ U := by
    apply U.smul_mem
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    by_cases hij : h j < h i
    · apply U.smul_mem
      apply le_iSup (fun p : {p : J × J // h p.2 < h p.1} ↦
        (LieModule.toEnd ℂ L[opp] L[opp] H).eigenspace (↑(h p.val.1) - ↑(h p.val.2))) ⟨(i,j), hij⟩
      apply Module.End.mem_eigenspace_iff.mpr
      exact lie_orthogonalPairingDiagonal_rootVector opp hopp _ _ i j
    · have hx : (X : M) i j = 0 := by
        change (A : M) i j - Matrix.diagonal a i j = 0
        rcases lt_or_eq_of_le (le_of_not_gt hij) with h | h
        · have hz : (A : M) i j = 0 := hA h
          rw [hz, Matrix.diagonal_apply_ne _ (fun he ↦ (ne_of_lt h) (congrArg _ he)), sub_zero]
        · have he := hi h
          subst j
          simp [a]
      rw [hx, zero_smul]
      exact U.zero_mem
  rwa [← orthogonalPairing_eq_sum_rootVectors opp hopp X] at hsum

end Triangular

end Langlands.RealCoveringGroups

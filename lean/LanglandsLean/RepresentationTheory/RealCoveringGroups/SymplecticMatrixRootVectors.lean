import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixDifferential
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Data.Matrix.Basis

/-!
# Root vectors for the diagonal symplectic Cartan

The signed difference of the two diagonal coordinates at a nonzero entry
determines its adjoint weight. The symplectic block equations give a standard
root vector of that weight, with entry one at the specified position.
-/

noncomputable section

open Matrix LieModule LieAlgebra
open scoped Matrix

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [DecidableEq ι]
local notation "SMat" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp ι ℝ

attribute [local instance] LieRing.ofAssociativeRing

/-- The diagonal coordinates on the defining representation of the split
symplectic Cartan. -/
def symplecticDiagonalCoordinate (h : ι → ℝ) : ι ⊕ ι → ℝ
  | .inl i => h i
  | .inr i => -h i

private def symmetricEntry (i j : ι) : Matrix ι ι ℝ :=
  if i = j then single i j 1 else single i j 1 + single j i 1

private theorem symmetricEntry_transpose (i j : ι) :
    (symmetricEntry i j)ᵀ = symmetricEntry i j := by
  by_cases hij : i = j
  · subst j
    simp [symmetricEntry, transpose_single]
  · simp [symmetricEntry, hij, transpose_single, add_comm]

private theorem symmetricEntry_apply (i j : ι) :
    symmetricEntry i j i j = 1 := by
  by_cases hij : i = j
  · simp [symmetricEntry, hij]
  · simp [symmetricEntry, hij, Ne.symm hij]

private theorem symmetricEntry_support {i j k l : ι}
    (h : symmetricEntry i j k l ≠ 0) :
    (i = k ∧ j = l) ∨ (j = k ∧ i = l) := by
  by_contra hn
  have h₁ : ¬(i = k ∧ j = l) := fun hk ↦ hn (Or.inl hk)
  have h₂ : ¬(j = k ∧ i = l) := fun hk ↦ hn (Or.inr hk)
  apply h
  by_cases hij : i = j
  · rw [symmetricEntry, if_pos hij, single_apply_of_ne i j 1 k l h₁]
  · rw [symmetricEntry, if_neg hij, Matrix.add_apply,
      single_apply_of_ne i j 1 k l h₁, single_apply_of_ne j i 1 k l h₂, add_zero]

private theorem symmetricEntry_comm (i j : ι) :
    symmetricEntry i j = symmetricEntry j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · simp [symmetricEntry, hij, Ne.symm hij, add_comm]

/-- For an off-diagonal position, the standard symplectic root vector
with entry one at that position. -/
def symplecticMatrixRootVector : (ι ⊕ ι) → (ι ⊕ ι) → SMat
  | .inl i, .inl j => fromBlocks (single i j 1) 0 0 (-single j i 1)
  | .inl i, .inr j => fromBlocks 0 (symmetricEntry i j) 0 0
  | .inr i, .inl j => fromBlocks 0 0 (symmetricEntry i j) 0
  | .inr i, .inr j => fromBlocks (-single j i 1) 0 0 (single i j 1)

/-- For a root supported on one symplectic coordinate pair, the difference
of the standard opposite root vectors is the elementary rotation generator.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem symplecticMatrixRootVector_long_difference (i : ι) :
    symplecticMatrixRootVector (.inl i) (.inr i) -
      symplecticMatrixRootVector (.inr i) (.inl i) =
      fromBlocks 0 (single i i 1) (-single i i 1) 0 := by
  ext (j | j) (k | k) <;> simp [Matrix.sub_apply, symplecticMatrixRootVector, symmetricEntry]

/-- On two distinct coordinate pairs, the opposite root vectors for a sum
root have the same symmetric pair of entries in opposite blocks.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem symplecticMatrixRootVector_sum_difference (i j : ι) (hij : i ≠ j) :
    let S : Matrix ι ι ℝ := single i j 1 + single j i 1
    symplecticMatrixRootVector (.inr i) (.inl j) -
      symplecticMatrixRootVector (.inl j) (.inr i) = fromBlocks 0 (-S) S 0 := by
  dsimp only
  ext (p | p) (q | q) <;>
    simp [Matrix.sub_apply, symplecticMatrixRootVector, symmetricEntry, hij, Ne.symm hij, add_comm]

/-- Transposition exchanges the standard generators at opposite positions.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem symplecticMatrixRootVector_transpose (p q : ι ⊕ ι) :
    (symplecticMatrixRootVector p q)ᵀ = symplecticMatrixRootVector q p := by
  cases p <;> cases q <;>
    simp [symplecticMatrixRootVector, fromBlocks_transpose, transpose_single,
      symmetricEntry_transpose, symmetricEntry_comm]

variable [Fintype ι]

/-- The standard root matrices lie in the actual symplectic Lie algebra.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem symplecticMatrixRootVector_mem (p q : ι ⊕ ι) :
    symplecticMatrixRootVector p q ∈ 𝔰𝔭 := by
  cases p <;> cases q <;>
    simp [symplecticMatrixRootVector, fromBlocks_mem_symplecticLie_iff,
      transpose_single, symmetricEntry_transpose]

omit [Fintype ι] in
/-- The specified entry of a standard root matrix is one.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem symplecticMatrixRootVector_apply (p q : ι ⊕ ι) :
    symplecticMatrixRootVector p q p q = 1 := by
  cases p <;> cases q <;>
    simp [symplecticMatrixRootVector, symmetricEntry_apply]

omit [Fintype ι] in
private theorem symplecticMatrixRootVector_support (h : ι → ℝ)
    {p q r s : ι ⊕ ι} (hE : symplecticMatrixRootVector p q r s ≠ 0) :
    symplecticDiagonalCoordinate h r - symplecticDiagonalCoordinate h s =
      symplecticDiagonalCoordinate h p - symplecticDiagonalCoordinate h q := by
  rcases p with i | i <;> rcases q with j | j <;>
    rcases r with k | k <;> rcases s with l | l <;>
    simp [symplecticMatrixRootVector] at hE
  all_goals simp only [symplecticDiagonalCoordinate]
  all_goals first
    | obtain ⟨rfl, rfl⟩ := (show _ ∧ _ by simpa [single_apply] using hE)
      ring
    | rcases symmetricEntry_support hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

private theorem diagonal_lie_entry (f : ι ⊕ ι → ℝ) (X : SMat) (p q : ι ⊕ ι) :
    ⁅diagonal f, X⁆ p q = (f p - f q) * X p q := by
  change ((diagonal f * X) - (X * diagonal f)) p q = _
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

/-- The adjoint weight of a standard root matrix is the difference of the
signed coordinates at its specified entry.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem lie_symplecticMatrixRootVector (h : ι → ℝ) (p q : ι ⊕ ι) :
    ⁅diagonal (symplecticDiagonalCoordinate h), symplecticMatrixRootVector p q⁆ =
      (symplecticDiagonalCoordinate h p - symplecticDiagonalCoordinate h q) •
        symplecticMatrixRootVector p q := by
  ext r s
  rw [diagonal_lie_entry]
  change _ = _ * symplecticMatrixRootVector p q r s
  by_cases hE : symplecticMatrixRootVector p q r s = 0
  · simp [hE]
  · rw [symplecticMatrixRootVector_support h hE]

private theorem symmetricEntry_cube (i j : ι) :
    symmetricEntry i j * symmetricEntry i j * symmetricEntry i j = symmetricEntry i j := by
  by_cases hij : i = j
  · subst j
    simp [symmetricEntry]
  · simp [symmetricEntry, hij, Ne.symm hij, add_mul, mul_add]

private theorem symplecticMatrixRootVector_mul_self {p q : ι ⊕ ι} (hpq : p ≠ q) :
    symplecticMatrixRootVector p q * symplecticMatrixRootVector p q = 0 := by
  rcases p with i | i <;> rcases q with j | j
  · have hij : i ≠ j := fun h ↦ hpq (congrArg Sum.inl h)
    simp [symplecticMatrixRootVector, fromBlocks_multiply, hij, Ne.symm hij]
  · simp [symplecticMatrixRootVector, fromBlocks_multiply]
  · simp [symplecticMatrixRootVector, fromBlocks_multiply]
  · have hij : i ≠ j := fun h ↦ hpq (congrArg Sum.inr h)
    simp [symplecticMatrixRootVector, fromBlocks_multiply, hij, Ne.symm hij]

private theorem symplecticMatrixRootVector_mul_transpose_mul (p q : ι ⊕ ι) :
    symplecticMatrixRootVector p q * symplecticMatrixRootVector q p *
      symplecticMatrixRootVector p q = symplecticMatrixRootVector p q := by
  cases p <;> cases q <;>
    simp [symplecticMatrixRootVector, fromBlocks_multiply, mul_neg, neg_mul,
      ← symmetricEntry_comm, symmetricEntry_cube]

/-- The standard opposite root vectors have the rank-one normalization.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem lie_lie_symplecticMatrixRootVector (p q : ι ⊕ ι) (hpq : p ≠ q) :
    ⁅⁅symplecticMatrixRootVector p q, symplecticMatrixRootVector q p⁆,
      symplecticMatrixRootVector p q⁆ = (2 : ℝ) • symplecticMatrixRootVector p q := by
  let E := symplecticMatrixRootVector p q
  let F := symplecticMatrixRootVector q p
  have h₁ : E * E = 0 := symplecticMatrixRootVector_mul_self hpq
  have h₂ : E * F * E = E := symplecticMatrixRootVector_mul_transpose_mul p q
  change (E * F - F * E) * E - E * (E * F - F * E) = (2 : ℝ) • E
  rw [sub_mul, mul_sub, h₂, mul_assoc F E E, h₁, mul_zero, sub_zero,
    ← mul_assoc E E F, h₁, zero_mul, ← mul_assoc E F E, h₂, zero_sub, sub_neg_eq_add, two_smul]

/-- Opposite scalar multiples satisfying the rank-one normalization have
reciprocal coefficients.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem symplecticMatrixRootVector_mul_coeff_eq_one (p q : ι ⊕ ι) (hpq : p ≠ q)
    {c b : ℝ} (hc : c ≠ 0)
    (h : let X := c • symplecticMatrixRootVector p q
         let Y := b • symplecticMatrixRootVector q p
         ⁅⁅X, Y⁆, X⁆ = (2 : ℝ) • X) :
    c * b = 1 := by
  dsimp only at h
  simp only [smul_lie, lie_smul, lie_lie_symplecticMatrixRootVector p q hpq] at h
  have he := congrArg (fun A : SMat ↦ A p q) h
  simp only [Matrix.smul_apply, smul_eq_mul, symplecticMatrixRootVector_apply, mul_one] at he
  apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hc)
  simpa only [one_mul, mul_assoc, mul_left_comm, mul_comm] using he

/-- A diagonal infinitesimal symplectic matrix has opposite entries on
paired coordinates.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem diagonal_eq_symplecticDiagonalCoordinate (X : 𝔰𝔭) (hX : (X : SMat).IsDiag) :
    (X : SMat) =
      diagonal (symplecticDiagonalCoordinate (fun i ↦ (X : SMat) (.inl i) (.inl i))) := by
  have hx := X.property
  rw [← fromBlocks_toBlocks (X : SMat), fromBlocks_mem_symplecticLie_iff] at hx
  have hd (i : ι) : (X : SMat) (.inr i) (.inr i) = -(X : SMat) (.inl i) (.inl i) :=
    congr_fun (congr_fun hx.1 i) i
  ext p q
  by_cases hpq : p = q
  · subst q
    rw [diagonal_apply_eq]
    cases p with
    | inl i => rfl
    | inr i => exact hd i
  · rw [hX hpq, diagonal_apply_ne _ hpq]

set_option maxHeartbeats 1600000 in
private theorem smul_symplecticMatrixRootVector_of_weight
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsKilling ℝ L] [IsTriangularizable ℝ a L]
    (d : L ≃ₗ⁅ℝ⁆ 𝔰𝔭) (hd : ∀ H ∈ a, (d H : SMat).IsDiag)
    (χ : Weight ℝ a L) (hχ : χ.IsNonZero) (p q : ι ⊕ ι)
    (hχpq : ∀ H : a, χ H =
      symplecticDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i)) p -
      symplecticDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i)) q)
    {X : L} (hX : X ∈ weightSpace L (χ : a → ℝ)) (hX₀ : X ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ c • symplecticMatrixRootVector p q = (d X : SMat) := by
  let E : 𝔰𝔭 := ⟨symplecticMatrixRootVector p q, symplecticMatrixRootVector_mem p q⟩
  have hE : d.symm E ∈ weightSpace L (χ : a → ℝ) := by
    apply (mem_weightSpace (χ : a → ℝ) (d.symm E)).mpr
    intro H
    apply d.injective
    apply Subtype.ext
    change (d ⁅(H : L), d.symm E⁆ : SMat) = (d (χ H • d.symm E) : SMat)
    rw [d.map_lie, map_smul, d.apply_symm_apply]
    change ⁅(d H : SMat), symplecticMatrixRootVector p q⁆ =
      χ H • symplecticMatrixRootVector p q
    rw [diagonal_eq_symplecticDiagonalCoordinate (d H) (hd H H.property),
      lie_symplecticMatrixRootVector, ← hχpq H]
  let e : rootSpace a (χ : a → ℝ) :=
    ⟨d.symm E, weightSpace_le_genWeightSpace L (χ : a → ℝ) hE⟩
  have he : e ≠ 0 := by
    intro he
    have he' : (d (e : L) : SMat) p q = 0 := by rw [he]; simp
    change (d (d.symm E) : SMat) p q = 0 at he'
    rw [d.apply_symm_apply] at he'
    exact one_ne_zero ((symplecticMatrixRootVector_apply p q).symm.trans he')
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one
    (IsKilling.finrank_rootSpace_eq_one χ hχ) he
      ⟨X, weightSpace_le_genWeightSpace L (χ : a → ℝ) hX⟩
  have hc₀ : c ≠ 0 := by
    rintro rfl
    have h := congrArg Subtype.val hc
    exact hX₀ (by simpa using h.symm)
  refine ⟨c, hc₀, ?_⟩
  have hc' := congrArg (fun Y : rootSpace a (χ : a → ℝ) ↦ (d (Y : L) : SMat)) hc
  change (d (c • d.symm E) : SMat) = (d X : SMat) at hc'
  rw [map_smul, d.apply_symm_apply] at hc'
  exact hc'

set_option maxHeartbeats 1600000 in
/-- Under an identification of the given Cartan with diagonal symplectic
matrices, each nonzero root vector is a nonzero multiple of a standard root
matrix. The index of a nonzero matrix entry determines the root functional.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem exists_smul_symplecticMatrixRootVector_of_mem_rootSpace
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsKilling ℝ L] [IsTriangularizable ℝ a L]
    (d : L ≃ₗ⁅ℝ⁆ 𝔰𝔭) (hd : ∀ H ∈ a, (d H : SMat).IsDiag)
    (α : a.root) {X : L} (hX : X ∈ weightSpace L (α.1 : a → ℝ)) (hX₀ : X ≠ 0) :
    ∃ p q : ι ⊕ ι, p ≠ q ∧
      (∀ H : a, α.1 H =
        symplecticDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i)) p -
        symplecticDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i)) q) ∧
      ∃ c : ℝ, c ≠ 0 ∧ c • symplecticMatrixRootVector p q = (d X : SMat) := by
  have hentry : ∃ p q, (d X : SMat) p q ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hX₀
    apply d.injective
    apply Subtype.ext
    ext p q
    simpa using hn p q
  obtain ⟨p, q, hpq⟩ := hentry
  let f (H : a) := symplecticDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i))
  have hdiag (H : a) : (d H : SMat) = diagonal (f H) :=
    diagonal_eq_symplecticDiagonalCoordinate (d H) (hd H H.property)
  have hα (H : a) : α.1 H = f H p - f H q := by
    have h : ⁅(H : L), X⁆ = α.1 H • X :=
      (mem_weightSpace (α.1 : a → ℝ) X).mp hX H
    have h' := congrArg (fun Y : L ↦ (d Y : SMat) p q) h
    change (d ⁅(H : L), X⁆ : SMat) p q = (d ((α.1 H) • X) : SMat) p q at h'
    rw [d.map_lie, map_smul] at h'
    change ⁅(d H : SMat), (d X : SMat)⁆ p q = (α.1 H) * (d X : SMat) p q at h'
    rw [hdiag H, diagonal_lie_entry] at h'
    exact (mul_right_cancel₀ hpq h').symm
  have hpq' : p ≠ q := by
    rintro rfl
    exact a.isNonZero_coe_root α (funext fun H ↦ by simpa using hα H)
  exact ⟨p, q, hpq', hα,
    smul_symplecticMatrixRootVector_of_weight a d hd α.1 (a.isNonZero_coe_root α) p q hα hX hX₀⟩

set_option maxHeartbeats 1600000 in
private theorem symplecticMatrixRootVector_opposite_coefficient
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsKilling ℝ L] [IsTriangularizable ℝ a L]
    (d : L ≃ₗ⁅ℝ⁆ 𝔰𝔭) (hd : ∀ H ∈ a, (d H : SMat).IsDiag)
    (α : a.root) {X Y : L}
    (hY : Y ∈ weightSpace L (-(α.1 : a → ℝ))) (hY₀ : Y ≠ 0)
    (hXY : ⁅⁅X, Y⁆, X⁆ = (2 : ℝ) • X)
    (p q : ι ⊕ ι) (hpq : p ≠ q)
    (hα : ∀ H : a, α.1 H =
      symplecticDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i)) p -
      symplecticDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i)) q)
    (c : ℝ) (hc : c ≠ 0) (hc' : c • symplecticMatrixRootVector p q = (d X : SMat)) :
    c⁻¹ • symplecticMatrixRootVector q p = (d Y : SMat) := by
  have hneg (H : a) : (-α.1) H =
      symplecticDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i)) q -
      symplecticDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i)) p := by
    rw [show (-α.1) H = -α.1 H from rfl, hα H, neg_sub]
  obtain ⟨b, _, hb⟩ := smul_symplecticMatrixRootVector_of_weight a d hd (-α.1)
    (a.isNonZero_coe_root α).neg q p hneg hY hY₀
  have hm := congrArg (fun Z : L ↦ (d Z : SMat)) hXY
  change (d ⁅⁅X, Y⁆, X⁆ : SMat) = (d ((2 : ℝ) • X) : SMat) at hm
  simp only [d.map_lie, map_smul] at hm
  change ⁅⁅(d X : SMat), (d Y : SMat)⁆, (d X : SMat)⁆ = (2 : ℝ) • (d X : SMat) at hm
  rw [← hc', ← hb] at hm
  have hcb := symplecticMatrixRootVector_mul_coeff_eq_one p q hpq hc hm
  have hb' : b = c⁻¹ := mul_left_cancel₀ hc (hcb.trans (mul_inv_cancel₀ hc).symm)
  exact hb' ▸ hb

set_option maxHeartbeats 1600000 in
/-- For any two positions giving the prescribed root functional, the
normalized opposite root vectors have reciprocal coefficients at those
positions.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem exists_symplecticMatrixRootVector_coefficients_at_positions
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsKilling ℝ L] [IsTriangularizable ℝ a L]
    (d : L ≃ₗ⁅ℝ⁆ 𝔰𝔭) (hd : ∀ H ∈ a, (d H : SMat).IsDiag)
    (α : a.root) {X Y : L}
    (hX : X ∈ weightSpace L (α.1 : a → ℝ)) (hX₀ : X ≠ 0)
    (hY : Y ∈ weightSpace L (-(α.1 : a → ℝ))) (hY₀ : Y ≠ 0)
    (hXY : ⁅⁅X, Y⁆, X⁆ = (2 : ℝ) • X)
    (p q : ι ⊕ ι) (hpq : p ≠ q)
    (hα : ∀ H : a, α.1 H =
      symplecticDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i)) p -
      symplecticDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i)) q) :
    ∃ c : ℝ, c ≠ 0 ∧ c • symplecticMatrixRootVector p q = (d X : SMat) ∧
      c⁻¹ • symplecticMatrixRootVector q p = (d Y : SMat) := by
  obtain ⟨c, hc, he⟩ := smul_symplecticMatrixRootVector_of_weight a d hd α.1
    (a.isNonZero_coe_root α) p q hα hX hX₀
  exact ⟨c, hc, he,
    symplecticMatrixRootVector_opposite_coefficient a d hd α hY hY₀ hXY p q hpq hα c hc he⟩

set_option maxHeartbeats 1600000 in
/-- A normalized pair of opposite root vectors has reciprocal coefficients
in the standard symplectic root matrices.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem exists_symplecticMatrixRootVector_of_opposite_pair
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsKilling ℝ L] [IsTriangularizable ℝ a L]
    (d : L ≃ₗ⁅ℝ⁆ 𝔰𝔭) (hd : ∀ H ∈ a, (d H : SMat).IsDiag)
    (α : a.root) {X Y : L}
    (hX : X ∈ weightSpace L (α.1 : a → ℝ)) (hX₀ : X ≠ 0)
    (hY : Y ∈ weightSpace L (-(α.1 : a → ℝ))) (hY₀ : Y ≠ 0)
    (hXY : ⁅⁅X, Y⁆, X⁆ = (2 : ℝ) • X) :
    ∃ p q : ι ⊕ ι, p ≠ q ∧
      (∀ H : a, α.1 H =
        symplecticDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i)) p -
        symplecticDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i)) q) ∧
      ∃ c : ℝ, c ≠ 0 ∧ c • symplecticMatrixRootVector p q = (d X : SMat) ∧
        c⁻¹ • symplecticMatrixRootVector q p = (d Y : SMat) := by
  obtain ⟨p, q, hpq, hα, c, hc, he⟩ :=
    exists_smul_symplecticMatrixRootVector_of_mem_rootSpace a d hd α hX hX₀
  exact ⟨p, q, hpq, hα, c, hc, he,
    symplecticMatrixRootVector_opposite_coefficient a d hd α hY hY₀ hXY p q hpq hα c hc he⟩

set_option maxHeartbeats 1600000 in
/-- If the Cartan maps onto the full diagonal symplectic Lie algebra, every
difference of distinct coordinates is the functional of an actual root.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem exists_symplectic_root_of_difference
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsKilling ℝ L] [IsTriangularizable ℝ a L]
    (d : L ≃ₗ⁅ℝ⁆ 𝔰𝔭) (hd : ∀ H : L, H ∈ a ↔ (d H : SMat).IsDiag)
    (i j : ι) (hij : i ≠ j) :
    ∃ α : a.root, ∀ H : a, α.1 H =
      (d H : SMat) (.inl i) (.inl i) - (d H : SMat) (.inl j) (.inl j) := by
  let χ (H : a) : ℝ :=
    (d H : SMat) (.inl i) (.inl i) - (d H : SMat) (.inl j) (.inl j)
  let E : 𝔰𝔭 :=
    ⟨symplecticMatrixRootVector (.inl i) (.inl j), symplecticMatrixRootVector_mem _ _⟩
  have hE : d.symm E ∈ weightSpace L χ := by
    apply (mem_weightSpace χ (d.symm E)).mpr
    intro H
    apply d.injective
    apply Subtype.ext
    change (d ⁅(H : L), d.symm E⁆ : SMat) = (d (χ H • d.symm E) : SMat)
    rw [d.map_lie, map_smul, d.apply_symm_apply]
    change ⁅(d H : SMat), symplecticMatrixRootVector (.inl i) (.inl j)⁆ =
      χ H • symplecticMatrixRootVector (.inl i) (.inl j)
    rw [diagonal_eq_symplecticDiagonalCoordinate (d H) ((hd H).mp H.property)]
    exact lie_symplecticMatrixRootVector _ _ _
  have he : d.symm E ≠ 0 := by
    intro he
    have hz := congrArg (fun X : L ↦ (d X : SMat) (.inl i) (.inl j)) he
    change (d (d.symm E) : SMat) (.inl i) (.inl j) = (d 0 : SMat) (.inl i) (.inl j) at hz
    rw [d.apply_symm_apply, map_zero] at hz
    change symplecticMatrixRootVector (.inl i) (.inl j) (.inl i) (.inl j) = 0 at hz
    exact one_ne_zero ((symplecticMatrixRootVector_apply _ _).symm.trans hz)
  let w : Weight ℝ a L := ⟨χ, fun h ↦ he (by
    simpa only [h, LieSubmodule.mem_bot] using weightSpace_le_genWeightSpace L χ hE)⟩
  let f : ι → ℝ := Pi.single i 1
  let H₀ : SMat := fromBlocks (diagonal f) 0 0 (-diagonal f)
  have hm : H₀ ∈ 𝔰𝔭 := by
    dsimp only [H₀]
    rw [fromBlocks_mem_symplecticLie_iff]
    simp
  have hdiag : H₀.IsDiag := by
    rintro (p | p) (q | q) hpq <;> simp_all [H₀]
  let H' : 𝔰𝔭 := ⟨H₀, hm⟩
  let H : a := ⟨d.symm H', (hd _).mpr (by rw [d.apply_symm_apply]; exact hdiag)⟩
  have hf (k : ι) : (d H : SMat) (.inl k) (.inl k) = f k := by
    change (d (d.symm H') : SMat) (.inl k) (.inl k) = f k
    rw [d.apply_symm_apply]
    exact diagonal_apply_eq f k
  have hw : w.IsNonZero := by
    intro hz
    have h := congrFun hz H
    change χ H = 0 at h
    have hi : f i = 1 := Pi.single_eq_same i 1
    have hj : f j = 0 := by simp [f, Ne.symm hij]
    exact one_ne_zero (by simpa only [χ, hf, hi, hj, sub_zero] using h)
  exact ⟨⟨w, by simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and] using hw⟩,
    fun _ ↦ rfl⟩

end Langlands.RealCoveringGroups

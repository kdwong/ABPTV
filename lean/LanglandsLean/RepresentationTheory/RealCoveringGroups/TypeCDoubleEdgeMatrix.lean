import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticStandardRootExponentials
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticOrthogonalComplexAction

/-! # Compact symplectic rotations at a double edge -/

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold

namespace Langlands.RealCoveringGroups

private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℝ
private abbrev M₄ := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ
private def shortGenerator : M₄ :=
  fromBlocks (!![0, 1; -1, 0] : M₂) 0 0 (!![0, 1; -1, 0] : M₂)
private def firstLongGenerator : M₄ :=
  fromBlocks 0 (-diagonal ![1, 0]) (diagonal ![1, 0]) 0
private def secondLongGenerator : M₄ :=
  fromBlocks 0 (-diagonal ![0, 1]) (diagonal ![0, 1]) 0

attribute [local instance] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

private theorem rankTwo_brackets :
    ⁅firstLongGenerator, secondLongGenerator⁆ = 0 ∧
    ⁅firstLongGenerator + secondLongGenerator, shortGenerator⁆ = 0 ∧
    ⁅firstLongGenerator, ⁅firstLongGenerator, shortGenerator⁆⁆ = -shortGenerator := by
  constructor
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [Ring.lie_def, firstLongGenerator, secondLongGenerator, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.diagonal_apply]
  constructor
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [Ring.lie_def, firstLongGenerator, secondLongGenerator, shortGenerator,
        Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.diagonal_apply]
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [Ring.lie_def, firstLongGenerator, shortGenerator, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.diagonal_apply]

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

local notation "R" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "KC" => symplecticOrthogonalSubgroup ι

private def extendGenerator (e : Fin 2 ⊕ β ≃ ι) : M₄ →ₗ[ℝ] R where
  toFun X := reindexAlgEquiv ℝ ℝ (symplecticBlockIndex e)
    (fromBlocks X 0 0 (0 : Matrix (β ⊕ β) (β ⊕ β) ℝ))
  map_add' X Y := by
    rw [← map_add]
    congr 1
    ext (i | i) (j | j) <;> simp
  map_smul' t X := by
    rw [← map_smul]
    congr 1
    ext (i | i) (j | j) <;> simp

private theorem extendGenerator_mul (e : Fin 2 ⊕ β ≃ ι) (X Y : M₄) :
    extendGenerator e (X * Y) = extendGenerator e X * extendGenerator e Y := by
  change (reindexAlgEquiv ℝ ℝ (symplecticBlockIndex e)) (fromBlocks (X * Y) 0 0 0) = _
  simp [extendGenerator, fromBlocks_multiply]

private theorem extendGenerator_lie (e : Fin 2 ⊕ β ≃ ι) (X Y : M₄) :
    extendGenerator e ⁅X, Y⁆ = ⁅extendGenerator e X, extendGenerator e Y⁆ := by
  simp only [Ring.lie_def, map_sub, extendGenerator_mul]

private theorem extendGenerator_apply (e : Fin 2 ⊕ β ≃ ι) (X : M₄)
    (p q : (Fin 2 ⊕ Fin 2) ⊕ (β ⊕ β)) :
    extendGenerator e X (symplecticBlockIndex e p) (symplecticBlockIndex e q) =
      fromBlocks X 0 0 (0 : Matrix (β ⊕ β) (β ⊕ β) ℝ) p q := by
  change fromBlocks X 0 0 (0 : Matrix (β ⊕ β) (β ⊕ β) ℝ)
    ((symplecticBlockIndex e).symm (symplecticBlockIndex e p))
    ((symplecticBlockIndex e).symm (symplecticBlockIndex e q)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

set_option maxHeartbeats 850000 in
private theorem extend_shortGenerator (e : Fin 2 ⊕ β ≃ ι) :
    let i := e (.inl 0)
    let j := e (.inl 1)
    extendGenerator e shortGenerator =
      symplecticMatrixRootVector (.inl i) (.inl j) - symplecticMatrixRootVector (.inl j) (.inl i) := by
  intro i j
  ext p q
  obtain ⟨p, rfl⟩ := (symplecticBlockIndex e).surjective p
  obtain ⟨q, rfl⟩ := (symplecticBlockIndex e).surjective q
  rw [extendGenerator_apply]
  rcases p with (p | p) | (p | p) <;> rcases q with (q | q) | (q | q) <;>
    simp [i, j, shortGenerator, symplecticMatrixRootVector, Matrix.sub_apply, Matrix.single_apply,
      symplecticBlockIndex, Equiv.sumSumSumComm, Equiv.sumCongr, e.injective.eq_iff]
  all_goals fin_cases p <;> fin_cases q <;> norm_num

set_option maxHeartbeats 850000 in
private theorem extend_longGenerator (e : Fin 2 ⊕ β ≃ ι) (k : Fin 2) :
    let i := e (.inl k)
    extendGenerator e (fromBlocks 0 (-single k k (1 : ℝ)) (single k k (1 : ℝ)) 0) =
      -(symplecticMatrixRootVector (.inl i) (.inr i) - symplecticMatrixRootVector (.inr i) (.inl i)) := by
  intro i
  rw [symplecticMatrixRootVector_long_difference]
  ext p q
  obtain ⟨p, rfl⟩ := (symplecticBlockIndex e).surjective p
  obtain ⟨q, rfl⟩ := (symplecticBlockIndex e).surjective q
  rw [extendGenerator_apply]
  rcases p with (p | p) | (p | p) <;> rcases q with (q | q) | (q | q) <;>
    simp [i, Matrix.single_apply, symplecticBlockIndex, Equiv.sumSumSumComm, Equiv.sumCongr,
      e.injective.eq_iff]

set_option maxHeartbeats 1000000 in
/-- The compact short difference generator and the two coordinate phase
generators satisfy the double-edge bracket relations on the actual
symplectic matrices, with the complementary coordinates fixed.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem typeC_compactDoubleEdge_matrix_brackets (i j : ι) (hij : i ≠ j) :
    let X := symplecticMatrixRootVector (.inl i) (.inl j) -
      symplecticMatrixRootVector (.inl j) (.inl i)
    let Y := -(symplecticMatrixRootVector (.inl i) (.inr i) -
      symplecticMatrixRootVector (.inr i) (.inl i))
    let Z := -(symplecticMatrixRootVector (.inl j) (.inr j) -
      symplecticMatrixRootVector (.inr j) (.inl j))
    ⁅Y, Z⁆ = (0 : R) ∧ ⁅Y + Z, X⁆ = 0 ∧ ⁅Y, ⁅Y, X⁆⁆ = -X := by
  let e := symplecticPairEquiv i j hij
  have h0 : diagonal (![1, 0] : Fin 2 → ℝ) = single 0 0 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.diagonal_apply, Matrix.single_apply]
  have h1 : diagonal (![0, 1] : Fin 2 → ℝ) = single 1 1 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.diagonal_apply, Matrix.single_apply]
  have hX := extend_shortGenerator e
  have hY := extend_longGenerator e 0
  have hZ := extend_longGenerator e 1
  dsimp only at hX hY hZ
  simp only [e, symplecticPairEquiv_zero, symplecticPairEquiv_one] at hX hY hZ
  dsimp only
  rw [← hX, ← hY, ← hZ, ← h0, ← h1]
  change ⁅extendGenerator e firstLongGenerator, extendGenerator e secondLongGenerator⁆ = 0 ∧
    ⁅extendGenerator e firstLongGenerator + extendGenerator e secondLongGenerator,
      extendGenerator e shortGenerator⁆ = 0 ∧
    ⁅extendGenerator e firstLongGenerator, ⁅extendGenerator e firstLongGenerator,
      extendGenerator e shortGenerator⁆⁆ = -extendGenerator e shortGenerator
  rw [← map_add, ← map_neg, ← extendGenerator_lie, ← extendGenerator_lie,
    ← extendGenerator_lie, ← extendGenerator_lie, rankTwo_brackets.1,
    rankTwo_brackets.2.1, rankTwo_brackets.2.2, map_zero]
  exact ⟨rfl, rfl, rfl⟩

end Langlands.RealCoveringGroups

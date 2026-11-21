import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicRootSpaces

/-! # Spanning by the block Lie algebra and the Borel in paired coordinates -/

noncomputable section

open Matrix
open scoped BigOperators

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℂ
local notation "L[" opp "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)

/-- The centralizer of a matrix in the paired orthogonal Lie algebra.

Blueprint: unitary_shimura.type_a_orthogonal_block_borel
-/
def orthogonalPairingMatrixCentralizer (opp : J → J) (D : M) : LieSubalgebra ℂ L[opp] where
  carrier := {X | Commute (X : M) D}
  zero_mem' := Commute.zero_left D
  add_mem' := fun hX hY ↦ hX.add_left hY
  smul_mem' := by
    intro a X hX
    change (a • (X : M)) * D = D * (a • (X : M))
    rw [smul_mul_assoc, mul_smul_comm, hX.eq]
  lie_mem' := by
    intro X Y hX hY
    change Commute ((X : M) * (Y : M) - (Y : M) * (X : M)) D
    exact (hX.mul_left hY).sub_left (hY.mul_left hX)

/-- Exchange the coordinates in precisely the pairs above the absolute
height threshold.

Blueprint: unitary_shimura.type_a_orthogonal_block_borel
-/
def orthogonalPairingBlockExchange (opp : J → J) (h : J → ℝ) (t : ℝ) (i : J) : J :=
  if t < |h i| then opp i else i

/-- The matrix sending coordinate vector $e_i$ to $s_i e_{\sigma(i)}$.

Blueprint: unitary_shimura.type_a_orthogonal_block_borel
-/
def orthogonalPairingMonomialMatrix (σ : J → J) (s : J → ℂ) : M :=
  Matrix.of fun i j ↦ if i = σ j then s j else 0

section Block

variable (opp : J → J) (h : J → ℝ) (t : ℝ)

local notation "σ" => orthogonalPairingBlockExchange opp h t
local notation "active" => fun i : J ↦ t < |h i|

omit [Fintype J] [DecidableEq J] in
private theorem blockExchange_abs (hh : ∀ i, h (opp i) = -h i) (i : J) :
    |h (σ i)| = |h i| := by
  unfold orthogonalPairingBlockExchange
  split <;> simp [hh]

omit [Fintype J] [DecidableEq J] in
private theorem blockExchange_involutive (ho : Function.Involutive opp)
    (hh : ∀ i, h (opp i) = -h i) : Function.Involutive σ := by
  intro i
  have hσ := blockExchange_abs opp h t hh i
  by_cases hi : active i
  · have hi' : active (σ i) := by
      change t < |h (σ i)|
      rwa [hσ]
    have he : σ i = opp i := if_pos hi
    exact (if_pos hi').trans ((congrArg opp he).trans (ho i))
  · have he : σ i = i := if_neg hi
    exact (congrArg σ he).trans he

omit [Fintype J] [DecidableEq J] in
private theorem blockExchange_commute (hh : ∀ i, h (opp i) = -h i) (i : J) :
    σ (opp i) = opp (σ i) := by
  unfold orthogonalPairingBlockExchange
  simp only [hh, abs_neg]
  split <;> rfl

omit [Fintype J] [DecidableEq J] in
private theorem blockExchange_reverses (hh : ∀ i, h (opp i) = -h i) {i j : J}
    (hij : h i < h j) (ha : active i ∨ active j) : h (σ j) < h (σ i) := by
  by_cases hi : active i <;> by_cases hj : active j
  · simpa only [orthogonalPairingBlockExchange, if_pos hi, if_pos hj, hh, neg_lt_neg_iff]
      using hij
  · have hlt : |h j| < |h i| := (le_of_not_gt hj).trans_lt hi
    have hab := abs_lt.mp hlt
    have hin : h i < 0 := by
      by_contra! hp
      rw [abs_of_nonneg hp] at hab
      exact (not_lt_of_ge hij.le) hab.2
    rw [orthogonalPairingBlockExchange, if_neg hj, orthogonalPairingBlockExchange, if_pos hi, hh]
    simpa only [abs_of_neg hin] using hab.2
  · have hlt : |h i| < |h j| := (le_of_not_gt hi).trans_lt hj
    have hab := abs_lt.mp hlt
    have hjp : 0 < h j := by
      by_contra! hn
      rw [abs_of_nonpos hn, neg_neg] at hab
      exact (not_lt_of_ge hij.le) hab.1
    rw [orthogonalPairingBlockExchange, if_pos hj, orthogonalPairingBlockExchange, if_neg hi, hh]
    simpa only [abs_of_pos hjp] using hab.1
  · exact (ha.elim hi hj).elim

end Block

private theorem monomial_mul_apply (σ : J → J) (hσ : Function.Involutive σ) (s : J → ℂ)
    (X : M) (i j : J) :
    (orthogonalPairingMonomialMatrix σ s * X) i j = s (σ i) * X (σ i) j := by
  have he (x : J) : i = σ x ↔ x = σ i := by
    constructor
    · rintro rfl
      exact (hσ x).symm
    · rintro rfl
      exact (hσ i).symm
  simp [Matrix.mul_apply, orthogonalPairingMonomialMatrix, he, ite_mul]

/-- Right multiplication by a monomial matrix selects and scales one
column for each coordinate.

Blueprint: unitary_shimura.type_a_orthogonal_block_borel
-/
theorem mul_orthogonalPairingMonomialMatrix_apply (σ : J → J) (s : J → ℂ)
    (X : M) (i j : J) :
    (X * orthogonalPairingMonomialMatrix σ s) i j = X i (σ j) * s j := by
  simp [Matrix.mul_apply, orthogonalPairingMonomialMatrix, mul_ite]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The Borel and the centralizer of the monomial block involution span
the paired orthogonal Lie algebra.

Blueprint: unitary_shimura.type_a_orthogonal_block_borel
-/
theorem orthogonalPairingMatrixCentralizer_sup_borel
    (opp : J → J) (ho : Function.Involutive opp) (h : J → ℝ)
    (hh : ∀ i, h (opp i) = -h i) (t : ℝ) (s : J → ℂ)
    (hs : ∀ i, s (orthogonalPairingBlockExchange opp h t i) * s i = 1)
    (hso : ∀ i, s (opp i) = s (orthogonalPairingBlockExchange opp h t i))
    (hs₀ : ∀ i, |h i| ≤ t → s i = -1) :
    let D := orthogonalPairingMonomialMatrix (orthogonalPairingBlockExchange opp h t) s
    (orthogonalPairingMatrixCentralizer opp D).toSubmodule ⊔
      (orthogonalPairingBorel opp h).toSubmodule = ⊤ := by
  classical
  intro D
  let σ := orthogonalPairingBlockExchange opp h t
  have hσ : Function.Involutive σ := blockExchange_involutive opp h t ho hh
  have hcomm (i : J) : σ (opp i) = opp (σ i) := blockExchange_commute opp h t hh i
  have habs (i : J) : |h (σ i)| = |h i| := blockExchange_abs opp h t hh i
  change (∀ i, s (σ i) * s i = 1) at hs
  change (∀ i, s (opp i) = s (σ i)) at hso
  let C := orthogonalPairingMatrixCentralizer opp D
  let T (X : M) : M := D * X * D
  have hT (X : M) (i j : J) : T X i j = s (σ i) * X (σ i) (σ j) * s j := by
    change (orthogonalPairingMonomialMatrix σ s * X * orthogonalPairingMonomialMatrix σ s) i j = _
    rw [mul_orthogonalPairingMonomialMatrix_apply, monomial_mul_apply _ hσ]
  have hD : D * D = 1 := by
    ext i j
    change (orthogonalPairingMonomialMatrix σ s * orthogonalPairingMonomialMatrix σ s) i j = _
    rw [monomial_mul_apply _ hσ]
    change s (σ i) * (if σ i = σ j then s j else 0) = (1 : M) i j
    by_cases he : i = j
    · subst j
      rw [if_pos (show σ i = σ i from rfl), Matrix.one_apply_eq, hs]
    · rw [if_neg (hσ.injective.ne he), mul_zero, Matrix.one_apply_ne he]
  have hTskew (X : M) (hX : X ∈ L[opp]) : T X ∈ L[opp] := by
    apply (mem_orthogonalPairingLieAlgebra_iff opp ho _).mpr
    intro i j
    have hX' := (mem_orthogonalPairingLieAlgebra_iff opp ho X).mp hX
    rw [hT, hT, hcomm j, hcomm i, hso (σ j), hσ j, hso i, hX']
    ring
  have hfixed (N : L[opp]) (hN : T (N : M) = N) : N ∈ C := by
    change (N : M) * D = D * (N : M)
    calc
      (N : M) * D = T (N : M) * D := congrArg (· * D) hN.symm
      _ = D * (N : M) := by
        change D * (N : M) * D * D = _
        rw [mul_assoc (D * (N : M)), hD, mul_one]
  apply top_unique
  intro X _
  let U : M := Matrix.of fun i j ↦ if |h i| ≤ t ∧ |h j| ≤ t then (X : M) i j else 0
  let Y : M := Matrix.of fun i j ↦
    if h i < h j ∧ (t < |h i| ∨ t < |h j|) then (X : M) i j else 0
  have hx := (mem_orthogonalPairingLieAlgebra_iff opp ho (X : M)).mp X.property
  have hU : U ∈ L[opp] := by
    apply (mem_orthogonalPairingLieAlgebra_iff opp ho U).mpr
    intro i j
    simp only [U, Matrix.of_apply, hh, abs_neg, and_comm, hx]
    split <;> simp
  have hY : Y ∈ L[opp] := by
    apply (mem_orthogonalPairingLieAlgebra_iff opp ho Y).mpr
    intro i j
    simp only [Y, Matrix.of_apply, hh, abs_neg, neg_lt_neg_iff, or_comm, hx]
    split <;> simp
  have hTU : T U = U := by
    ext i j
    rw [hT]
    simp only [U, Matrix.of_apply, habs]
    by_cases ha : |h i| ≤ t ∧ |h j| ≤ t
    · have hi : σ i = i := if_neg (not_lt.mpr ha.1)
      have hj : σ j = j := if_neg (not_lt.mpr ha.2)
      rw [hi, hj]
      simp only [hs₀ i ha.1, hs₀ j ha.2, if_pos ha, neg_one_mul, mul_neg_one, neg_neg]
    · simp only [if_neg ha, mul_zero, zero_mul]
  let N : L[opp] := ⟨U + Y + T Y, add_mem (add_mem hU hY) (hTskew Y hY)⟩
  have hN : T (N : M) = N := by
    change D * (U + Y + D * Y * D) * D = U + Y + D * Y * D
    simp only [mul_add, add_mul]
    change T U + T Y + T (T Y) = U + Y + T Y
    have hTT : T (T Y) = Y := by
      calc
        T (T Y) = (D * D) * Y * (D * D) := by simp only [T, mul_assoc]
        _ = Y := by rw [hD, one_mul, mul_one]
    rw [hTU, hTT, add_right_comm]
  refine Submodule.mem_sup.mpr ⟨N, hfixed N hN, X - N, ?_, by abel⟩
  intro i j hij
  have hYT : T Y i j = 0 := by
    rw [hT]
    by_cases ha : t < |h i| ∨ t < |h j|
    · have hr : h (σ j) < h (σ i) := blockExchange_reverses opp h t hh hij ha
      have hz : ¬ (h (σ i) < h (σ j) ∧ (t < |h (σ i)| ∨ t < |h (σ j)|)) :=
        fun he ↦ (not_lt.mpr hr.le) he.1
      simp only [Y, Matrix.of_apply, if_neg hz, mul_zero, zero_mul]
    · have hz : ¬ (h (σ i) < h (σ j) ∧ (t < |h (σ i)| ∨ t < |h (σ j)|)) := by
        intro he
        apply ha
        simpa only [habs] using he.2
      simp only [Y, Matrix.of_apply, if_neg hz, mul_zero, zero_mul]
  change (X : M) i j - (U i j + Y i j + T Y i j) = 0
  rw [hYT, add_zero]
  by_cases ha : t < |h i| ∨ t < |h j|
  · have hau : ¬(|h i| ≤ t ∧ |h j| ≤ t) := fun hu ↦ ha.elim (not_lt.mpr hu.1) (not_lt.mpr hu.2)
    have hay : h i < h j ∧ (t < |h i| ∨ t < |h j|) := ⟨hij, ha⟩
    simp only [U, Y, Matrix.of_apply, if_neg hau, if_pos hay, zero_add, sub_self]
  · have hau : |h i| ≤ t ∧ |h j| ≤ t := ⟨le_of_not_gt (fun hi ↦ ha (Or.inl hi)),
      le_of_not_gt (fun hj ↦ ha (Or.inr hj))⟩
    simp only [U, Y, Matrix.of_apply, if_pos hau, ha, and_false, if_false, add_zero, sub_self]

end Langlands.RealCoveringGroups

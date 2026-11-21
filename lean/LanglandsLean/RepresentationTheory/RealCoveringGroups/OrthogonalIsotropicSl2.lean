import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicRootSpaces
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicHighestWeights
import Mathlib.Algebra.Lie.Sl2

/-! # Rank-one triples for the orthogonal root directions -/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [DecidableEq J]

attribute [local instance] LieRing.ofAssociativeRing

local notation "M" => Matrix J J ℂ
local notation "L[" opp "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)

variable (opp : J → J) (hopp : Function.Involutive opp)

local notation "R[" i "," j "]" => orthogonalPairingRootVector opp hopp i j
local notation "E[" i "," j "]" => (Matrix.single i j (1 : ℂ) : M)

private theorem coroot_long_matrix (i j : J) :
    ((R[i,i] - R[j,j] : L[opp]) : M) = Matrix.diagonal (fun k ↦
      ((if k = i then 1 else 0) - (if k = opp i then 1 else 0)) -
      ((if k = j then 1 else 0) - (if k = opp j then 1 else 0))) := by
  ext p q
  by_cases h : p = q
  · subst q
    change E[i,i] p p - E[opp i,opp i] p p - (E[j,j] p p - E[opp j,opp j] p p) = _
    simp [Matrix.single_apply, eq_comm]
  · have hs (k : J) : E[k,k] p q = 0 := by
      apply Matrix.single_apply_of_ne
      exact fun he ↦ h (he.1.symm.trans he.2)
    change E[i,i] p q - E[opp i,opp i] p q - (E[j,j] p q - E[opp j,opp j] p q) = _
    simp [hs, Matrix.diagonal_apply_ne _ h]

/-- Two oppositely weighted paired matrix units joining distinct isotropic
pairs give an $\mathfrak{sl}_2$ triple with the diagonal difference.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem isSl2Triple_orthogonalPairing_long
    (i j : J) (hij : i ≠ j) (hi : opp i ≠ i) (hj : opp j ≠ j) (ho : opp i ≠ j) :
    IsSl2Triple (R[i,i] - R[j,j]) R[i,j] R[j,i] := by
  have ho' : opp j ≠ i := fun he ↦ ho (by rw [← he, hopp])
  have hd := coroot_long_matrix opp hopp i j
  let h : J → ℂ := fun k ↦ ((if k = i then 1 else 0) - (if k = opp i then 1 else 0)) -
    ((if k = j then 1 else 0) - (if k = opp j then 1 else 0))
  have h₁ : h i = 1 := by simp [h, hij, Ne.symm hi, Ne.symm ho']
  have h₂ : h j = -1 := by simp [h, Ne.symm hij, Ne.symm hj, Ne.symm ho]
  have h₃ (k : J) : h (opp k) = -h k := by
    let H := R[i,i] - R[j,j]
    have he := (mem_orthogonalPairingLieAlgebra_iff opp hopp (H : M)).mp H.property k k
    change (H : M) = Matrix.diagonal h at hd
    rw [hd, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at he
    exact he
  have hH : R[i,i] - R[j,j] = orthogonalPairingDiagonal opp hopp h h₃ := Subtype.ext hd
  constructor
  · intro he
    have hz := congrArg (fun X : L[opp] ↦ (X : M) i i) he
    change ((R[i,i] - R[j,j] : L[opp]) : M) i i = (0 : ℂ) at hz
    rw [hd, Matrix.diagonal_apply_eq] at hz
    exact one_ne_zero (h₁.symm.trans hz)
  · apply Subtype.ext
    change ⁅E[i,j] - E[opp j,opp i], E[j,i] - E[opp i,opp j]⁆ =
      E[i,i] - E[opp i,opp i] - (E[j,j] - E[opp j,opp j])
    simp [Ring.lie_def, sub_mul, mul_sub, ho, Ne.symm ho, ho', Ne.symm ho']
    abel
  · rw [hH, lie_orthogonalPairingDiagonal_rootVector, h₁, h₂]
    have he : (1 : ℂ) - -1 = 2 := by norm_num
    rw [he, two_smul, two_nsmul]
  · rw [hH, lie_orthogonalPairingDiagonal_rootVector, h₁, h₂]
    have he : (-1 : ℂ) - 1 = -(2 : ℂ) := by norm_num
    rw [he, neg_smul, two_smul, two_nsmul]


/-- An isotropic coordinate and an orthogonal coordinate fixed by the
opposite involution give the short-root $\mathfrak{sl}_2$ triple.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem isSl2Triple_orthogonalPairing_short
    (i j : J) (hi : opp i ≠ i) (hj : opp j = j) (hij : i ≠ j) :
    IsSl2Triple (2 • R[i,i]) R[i,j] (2 • R[j,i]) := by
  have ho : opp i ≠ j := fun he ↦ hij (by simpa only [hopp i, hj] using congrArg opp he)
  let h : J → ℂ := fun k ↦ (if k = i then 1 else 0) - (if k = opp i then 1 else 0)
  have hdiag : (R[i,i] : M) = Matrix.diagonal h := by
    have hz : R[j,j] = 0 := by
      apply Subtype.ext
      change E[j,j] - E[opp j,opp j] = 0
      rw [hj, sub_self]
    have he := coroot_long_matrix opp hopp i j
    rw [hz, sub_zero, hj] at he
    simpa only [sub_self, sub_zero, h] using he
  have h₁ : h i = 1 := by simp [h, Ne.symm hi]
  have h₂ : h j = 0 := by simp [h, Ne.symm hij, Ne.symm ho]
  have h₃ (k : J) : h (opp k) = -h k := by
    have he := (mem_orthogonalPairingLieAlgebra_iff opp hopp _).mp (R[i,i]).property k k
    rw [hdiag, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at he
    exact he
  have hH : R[i,i] = orthogonalPairingDiagonal opp hopp h h₃ := Subtype.ext hdiag
  have hpos : ⁅R[i,i], R[i,j]⁆ = R[i,j] := by
    rw [hH, lie_orthogonalPairingDiagonal_rootVector, h₁, h₂, sub_zero, one_smul]
  have hneg : ⁅R[i,i], R[j,i]⁆ = -R[j,i] := by
    rw [hH, lie_orthogonalPairingDiagonal_rootVector, h₁, h₂, zero_sub, neg_smul, one_smul]
  have hbr : ⁅R[i,j], R[j,i]⁆ = R[i,i] := by
    apply Subtype.ext
    change ⁅E[i,j] - E[opp j,opp i], E[j,i] - E[opp i,opp j]⁆ = E[i,i] - E[opp i,opp i]
    rw [hj]
    simp [Ring.lie_def, sub_mul, mul_sub, ho, Ne.symm ho, hij, Ne.symm hij]
    abel
  constructor
  · intro hz
    have he := congrArg (fun A : L[opp] ↦ (A : M) i i) hz
    change (2 • (R[i,i] : M)) i i = (0 : ℂ) at he
    rw [hdiag, two_nsmul, Matrix.add_apply, Matrix.diagonal_apply_eq, h₁] at he
    norm_num at he
  · rw [two_nsmul, lie_add, hbr, two_nsmul]
  · simp only [two_nsmul, add_lie, hpos]
  · simp only [two_nsmul, add_lie, lie_add, hneg, neg_add_rev]


/-- Replacing the diagonal coordinate by its opposite negates the
corresponding weight.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem orthogonalPairingRootVector_opposite_diagonal (i : J) :
    R[opp i,opp i] = -R[i,i] := by
  apply Subtype.ext
  change E[opp i,opp i] - E[opp (opp i),opp (opp i)] = -(E[i,i] - E[opp i,opp i])
  rw [hopp, neg_sub]

section HighestWeights

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRingModule L[opp] V] [LieModule ℂ L[opp] V] [Module.Finite ℂ V]

/-- A primitive vector for a long orthogonal root has nonnegative
difference of its two corresponding diagonal weights.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem orthogonalPairing_weight_le_of_long_root
    (i j : J) (hij : i ≠ j) (hi : opp i ≠ i) (hj : opp j ≠ j) (ho : opp i ≠ j)
    (v : V) (hv : v ≠ 0) (m n : ℤ)
    (hm : ⁅R[i,i], v⁆ = (m : ℂ) • v) (hn : ⁅R[j,j], v⁆ = (n : ℂ) • v)
    (he : ⁅R[i,j], v⁆ = 0) : n ≤ m := by
  have ht := isSl2Triple_orthogonalPairing_long opp hopp i j hij hi hj ho
  have hp : ht.HasPrimitiveVectorWith v ((m - n : ℤ) : ℂ) := by
    refine ⟨hv, ?_, he⟩
    rw [sub_lie, hm, hn, Int.cast_sub, sub_smul]
  obtain ⟨q, hq⟩ := hp.exists_nat
  have hq' : m - n = (q : ℤ) := by exact_mod_cast hq
  omega

/-- A primitive vector for an odd orthogonal short root has nonnegative
weight on the isotropic coordinate of that root.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem orthogonalPairing_weight_nonneg_of_short_root
    (i j : J) (hi : opp i ≠ i) (hj : opp j = j) (hij : i ≠ j)
    (v : V) (hv : v ≠ 0) (m : ℤ) (hm : ⁅R[i,i], v⁆ = (m : ℂ) • v)
    (he : ⁅R[i,j], v⁆ = 0) : 0 ≤ m := by
  have ht := isSl2Triple_orthogonalPairing_short opp hopp i j hi hj hij
  have hp : ht.HasPrimitiveVectorWith v ((2 * m : ℤ) : ℂ) := by
    refine ⟨hv, ?_, he⟩
    rw [two_nsmul, add_lie, hm, ← add_smul, Int.cast_mul, Int.cast_ofNat, two_mul]
  obtain ⟨q, hq⟩ := hp.exists_nat
  have hq' : 2 * m = (q : ℤ) := by exact_mod_cast hq
  omega


/-- The two long-root inequalities give dominance for both signs of the
second coordinate of a distinct isotropic pair.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem orthogonalPairing_abs_weight_le_of_long_roots
    (i j : J) (hij : i ≠ j) (hi : opp i ≠ i) (hj : opp j ≠ j) (ho : opp i ≠ j)
    (v : V) (hv : v ≠ 0) (m n : ℤ)
    (hm : ⁅R[i,i], v⁆ = (m : ℂ) • v) (hn : ⁅R[j,j], v⁆ = (n : ℂ) • v)
    (he : ⁅R[i,j], v⁆ = 0) (he' : ⁅R[i,opp j], v⁆ = 0) : |n| ≤ m := by
  have h₁ := orthogonalPairing_weight_le_of_long_root opp hopp i j hij hi hj ho v hv m n hm hn he
  have ho' : i ≠ opp j := fun heq ↦ ho (by rw [heq, hopp])
  have hhj : opp (opp j) ≠ opp j := by simpa only [hopp j] using Ne.symm hj
  have hii : opp i ≠ opp j := hopp.injective.ne hij
  have hn' : ⁅R[opp j,opp j], v⁆ = ((-n : ℤ) : ℂ) • v := by
    rw [orthogonalPairingRootVector_opposite_diagonal, neg_lie, hn, Int.cast_neg, neg_smul]
  have h₂ := orthogonalPairing_weight_le_of_long_root opp hopp i (opp j) ho' hi hhj hii
    v hv m (-n) hm hn' he'
  exact abs_le.mpr ⟨by omega, h₁⟩


/-- On any ordered family of isotropic coordinates with positive values
strictly decreasing for the chosen diagonal, a maximal eigenvector with
integral diagonal weights satisfies the orthogonal dominance inequalities.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem orthogonalPairing_dominance_of_maximal
    {ι : Type*} [Preorder ι] (e : ι ↪ J)
    (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i)
    (hpos : ∀ i, 0 < h (e i)) (hdec : StrictAnti (h ∘ e))
    (m : ι → ℤ) (v : V) (hv : v ≠ 0) (z : ℂ)
    (hD : ∀ i, ⁅R[e i,e i], v⁆ = (m i : ℂ) • v)
    (hHv : ⁅orthogonalPairingDiagonal opp hopp (fun i ↦ (h i : ℂ))
      (by intro i; rw [hh, Complex.ofReal_neg]), v⁆ = z • v)
    (hmax : ∀ (a : ℂ) (w : V), w ≠ 0 →
      ⁅orthogonalPairingDiagonal opp hopp (fun i ↦ (h i : ℂ))
        (by intro i; rw [hh, Complex.ofReal_neg]), w⁆ = a • w → a.re ≤ z.re) :
    (∀ i j, i < j → |m j| ≤ m i) ∧ (∀ k, opp k = k → ∀ i, 0 ≤ m i) := by
  have hop (i : ι) : h (opp (e i)) < 0 := by
    rw [hh]
    exact neg_neg_of_pos (hpos i)
  have hne (i j : ι) : opp (e i) ≠ e j :=
    fun he ↦ (lt_asymm (hop i) (he ▸ hpos j))
  constructor
  · intro i j hij
    apply orthogonalPairing_abs_weight_le_of_long_roots opp hopp (e i) (e j)
      (e.injective.ne hij.ne) (hne i i) (hne j j) (hne i j) v hv (m i) (m j) (hD i) (hD j)
    · exact orthogonalPairingRootVector_lie_eq_zero_of_maximal hopp h hh z v hHv hmax _ _ (hdec hij)
    · exact orthogonalPairingRootVector_lie_eq_zero_of_maximal hopp h hh z v hHv hmax _ _
        ((hop j).trans (hpos i))
  · intro k hk i
    have hzero : h k = 0 := by
      have he := hh k
      rw [hk] at he
      linarith
    have hlt : h k < h (e i) := hzero ▸ hpos i
    exact orthogonalPairing_weight_nonneg_of_short_root opp hopp (e i) k (hne i i) hk
      (fun he ↦ hlt.ne (congrArg h he).symm) v hv (m i) (hD i)
      (orthogonalPairingRootVector_lie_eq_zero_of_maximal hopp h hh z v hHv hmax _ _ hlt)

end HighestWeights

end Langlands.RealCoveringGroups

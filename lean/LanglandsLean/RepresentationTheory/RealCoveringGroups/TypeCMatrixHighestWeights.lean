import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightLowering
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPhaseHighestWeights
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Highest-weight lines for the compact type C phase bounds -/

noncomputable section

open Matrix
open scoped BigOperators

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {ι V : Type*} [Fintype ι] [LinearOrder ι]

local notation "L" => Matrix ι ι ℂ

private def upper : LieSubalgebra ℂ L where
  carrier := {A | A.IsUpperTriangular}
  zero_mem' := Matrix.blockTriangular_zero
  add_mem' := Matrix.BlockTriangular.add
  smul_mem' := by
    intro c A hA i j h
    rw [Matrix.smul_apply, hA h, smul_zero]
  lie_mem' := by
    intro A B hA hB
    exact (hA.mul hB).sub (hB.mul hA)

private theorem strictLower_mul {A B : L}
    (hA : ∀ i j, i ≤ j → A i j = 0) (hB : ∀ i j, i ≤ j → B i j = 0) :
    ∀ i j, i ≤ j → (A * B) i j = 0 := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : i ≤ k
  · rw [hA i k h, zero_mul]
  · rw [hB k j ((le_of_lt (lt_of_not_ge h)).trans hij), mul_zero]

private def strictLower : LieSubalgebra ℂ L where
  carrier := {A | ∀ i j, i ≤ j → A i j = 0}
  zero_mem' := by intro i j _; rfl
  add_mem' := by
    intro A B hA hB i j h
    rw [Matrix.add_apply, hA i j h, hB i j h, zero_add]
  smul_mem' := by
    intro c A hA i j h
    rw [Matrix.smul_apply, hA i j h, smul_zero]
  lie_mem' := by
    intro A B hA hB i j h
    change (A * B - B * A) i j = 0
    rw [Matrix.sub_apply, strictLower_mul hA hB i j h, strictLower_mul hB hA i j h, sub_zero]

private theorem strictLower_sup_upper :
    (strictLower (ι := ι)).toSubmodule ⊔ (upper (ι := ι)).toSubmodule = ⊤ := by
  apply top_unique
  intro A _
  let N : L := Matrix.of (fun i j ↦ if j < i then A i j else 0)
  refine Submodule.mem_sup.mpr ⟨N, ?_, A - N, ?_, by abel⟩
  · intro i j h
    simp [N, not_lt_of_ge h]
  · intro i j h
    change j < i at h
    simp [N, h]

private theorem diagonal_lie_single (a : ι → ℂ) (i j : ι) (c : ℂ) :
    ⁅diagonal a, Matrix.single i j c⁆ = (a i - a j) • Matrix.single i j c := by
  ext k l
  change (diagonal a * Matrix.single i j c - Matrix.single i j c * diagonal a) k l = _
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply]
  by_cases h : k = i ∧ l = j
  · obtain ⟨rfl, rfl⟩ := h
    simp [smul_eq_mul]
    ring
  · have h' : ¬(i = k ∧ j = l) := fun ⟨hi, hj⟩ ↦ h ⟨hi.symm, hj.symm⟩
    rw [Matrix.single_apply_of_ne i j c k l h', mul_zero, zero_mul, sub_zero, smul_zero]

omit [Fintype ι] in
private theorem single_eq_smul_one (i j : ι) (c : ℂ) :
    Matrix.single i j c = c • Matrix.single i j (1 : ℂ) := by
  rw [Matrix.smul_single, smul_eq_mul, mul_one]

variable [AddCommGroup V] [Module ℂ V] [LieRingModule (Matrix ι ι ℂ) V]
  [LieModule ℂ (Matrix ι ι ℂ) V]

/-- A matrix unit shifts a simultaneous diagonal weight by the corresponding
coordinate difference.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem matrixSingle_lie_of_diagonalWeight
    (m : ι → ℤ) (v : V) (hv : ∀ k, ⁅Matrix.single k k (1 : ℂ), v⁆ = (m k : ℂ) • v)
    (i j k : ι) :
    ⁅Matrix.single k k (1 : ℂ), ⁅Matrix.single i j (1 : ℂ), v⁆⁆ =
      (((m + Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ) : ι → ℤ) k : ℤ) : ℂ) •
        ⁅Matrix.single i j (1 : ℂ), v⁆ := by
  have h := diagonal_lie_single (Pi.single k (1 : ℂ)) i j 1
  rw [Matrix.diagonal_single] at h
  rw [leibniz_lie, h, hv, smul_lie, lie_smul, ← add_smul]
  congr 1
  simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add]
  by_cases hik : i = k <;> by_cases hjk : j = k <;>
    simp [hik, hjk, eq_comm] <;> ring

/-- The matrix units for two distinct indices form an $\mathfrak{sl}_2$ triple. -/
private theorem matrixSingle_isSl2Triple (i j : ι) (hij : i ≠ j) :
    IsSl2Triple (Matrix.single i i (1 : ℂ) - Matrix.single j j 1)
      (Matrix.single i j 1) (Matrix.single j i 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have he := congrArg (fun A : L ↦ A i i) h
    simp [hij.symm] at he
  · change Matrix.single i j (1 : ℂ) * Matrix.single j i 1 -
      Matrix.single j i 1 * Matrix.single i j 1 = _
    simp
  · rw [sub_lie, ← Matrix.diagonal_single i, ← Matrix.diagonal_single j,
      diagonal_lie_single, diagonal_lie_single]
    simp [Pi.single_eq_of_ne, hij, hij.symm, two_smul]
  · rw [sub_lie, ← Matrix.diagonal_single i, ← Matrix.diagonal_single j,
      diagonal_lie_single, diagonal_lie_single]
    simp [Pi.single_eq_of_ne, hij, hij.symm, two_smul, neg_smul, sub_eq_add_neg]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- A finite-dimensional matrix Lie algebra module with an occurring integral
diagonal weight and the zero-total type C bounds has a dominant integral
highest-weight vector. Its diagonal weight has entries in $\{-1,0,1\}$,
with equally many $1$ and $-1$ entries.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem exists_typeC_highestWeightVector_of_zero_total [Module.Finite ℂ V]
    (a : ι → ℝ) (ha : StrictAnti a)
    (hocc : ∃ m : ι → ℤ, ∃ v : V, v ≠ 0 ∧
      ∀ i, ⁅Matrix.single i i (1 : ℂ), v⁆ = (m i : ℂ) • v)
    (hlevel : ∀ (m : ι → ℤ) (v : V), v ≠ 0 →
      (∀ i, ⁅Matrix.single i i (1 : ℂ), v⁆ = (m i : ℂ) • v) →
      (∀ i, |m i| ≤ 2) ∧ (∀ i j, |m i - m j| ≤ 2) ∧ ∑ i, m i = 0) :
    ∃ (m : ι → ℤ) (v : V), v ≠ 0 ∧
      (∀ i, ⁅Matrix.single i i (1 : ℂ), v⁆ = (m i : ℂ) • v) ∧
      (∀ i j : ι, i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0) ∧ Antitone m ∧
      (∀ i, m i = -1 ∨ m i = 0 ∨ m i = 1) ∧
      (Finset.univ.filter fun i ↦ m i = 1).card =
        (Finset.univ.filter fun i ↦ m i = -1).card := by
  classical
  let S : Set (ι → ℤ) := {m | ∃ v : V, v ≠ 0 ∧
    ∀ i, ⁅Matrix.single i i (1 : ℂ), v⁆ = (m i : ℂ) • v}
  have hS : S.Finite := by
    refine (Set.Finite.pi fun _ : ι ↦ (Finset.Icc (-2 : ℤ) 2).finite_toSet).subset ?_
    rintro m ⟨v, hv, hw⟩
    intro i _
    exact Finset.mem_Icc.mpr (abs_le.mp ((hlevel m v hv hw).1 i))
  let f (m : ι → ℤ) : ℝ := ∑ i, a i * (m i : ℝ)
  obtain ⟨m, ⟨v, hv, hw⟩, hmax⟩ := Set.exists_max_image S f hS hocc
  have hkill (i j : ι) (hij : i < j) : ⁅Matrix.single i j (1 : ℂ), v⁆ = 0 := by
    by_contra hne
    let w := m + Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ)
    have hm := hmax w ⟨_, hne, matrixSingle_lie_of_diagonalWeight m v hw i j⟩
    have hf : f w = f m + a i - a j := by
      simp only [f, w, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub,
        mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs (k : ι) : ∑ l, a l * (((Pi.single k (1 : ℤ) : ι → ℤ) l : ℤ) : ℝ) = a k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hne'
          simp [Pi.single_eq_of_ne hne']
        · simp
      rw [hs i, hs j]
    rw [hf] at hm
    linarith [ha hij]
  have hdom : Antitone m := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hT := matrixSingle_isSl2Triple i j hlt.ne
    have hp : hT.HasPrimitiveVectorWith v ((m i - m j : ℤ) : ℂ) := by
      refine ⟨hv, ?_, hkill i j hlt⟩
      rw [sub_lie, hw, hw, Int.cast_sub, sub_smul]
    obtain ⟨r, hr⟩ := hp.exists_nat
    have hr' : m i - m j = (r : ℤ) := by exact_mod_cast hr
    omega
  obtain ⟨hb, hd, ht⟩ := hlevel m v hv hw
  exact ⟨m, v, hv, hw, hkill, hdom, typeC_phaseWeight_entries_of_sum_eq_zero m hb hd ht,
    typeC_phaseWeight_card_supports_of_sum_eq_zero m hb hd ht⟩

set_option backward.isDefEq.respectTransparency false in
/-- A highest-weight vector of diagonal weight zero in a complex matrix
Lie algebra module is annihilated by the whole Lie algebra.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem matrix_lie_eq_zero_of_highestWeight_zero [Module.Finite ℂ V]
    (v : V) (hv : v ≠ 0)
    (hd : ∀ i : ι, ⁅Matrix.single i i (1 : ℂ), v⁆ = 0)
    (hu : ∀ i j : ι, i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0)
    (X : L) : ⁅X, v⁆ = 0 := by
  have hl (i j : ι) (hij : j < i) : ⁅Matrix.single i j (1 : ℂ), v⁆ = 0 := by
    have hT := matrixSingle_isSl2Triple j i hij.ne
    have hp : hT.HasPrimitiveVectorWith v (0 : ℂ) := by
      refine ⟨hv, ?_, hu j i hij⟩
      rw [sub_lie, hd, hd, sub_zero, zero_smul]
    have h := hp.pow_toEnd_f_eq_zero_of_eq_nat (n := 0) (by simp)
    simpa only [zero_add, pow_one, LieModule.toEnd_apply_apply] using h
  rw [Matrix.matrix_eq_sum_single X, sum_lie]
  apply Finset.sum_eq_zero
  intro i _
  rw [sum_lie]
  apply Finset.sum_eq_zero
  intro j _
  rw [single_eq_smul_one, smul_lie]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [hu i j hij, smul_zero]
  · rw [hd i, smul_zero]
  · rw [hl i j hji, smul_zero]

private theorem diagonal_lie_of_diagonalWeight
    (a : ι → ℝ) (m : ι → ℤ) (x : V)
    (hv : ∀ i, ⁅Matrix.single i i (1 : ℂ), x⁆ = (m i : ℂ) • x) :
    ⁅diagonal (fun i ↦ (a i : ℂ)), x⁆ = (∑ i, (a i : ℂ) * (m i : ℂ)) • x := by
  rw [← Matrix.sum_single_eq_diagonal, sum_lie, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [single_eq_smul_one, smul_lie, hv, smul_smul]

private theorem upper_lie_of_diagonalWeight
    (m : ι → ℤ) (v : V)
    (hv : ∀ i, ⁅Matrix.single i i (1 : ℂ), v⁆ = (m i : ℂ) • v)
    (hkill : ∀ i j : ι, i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0)
    (B : L) (hB : B ∈ (upper (ι := ι))) :
    ⁅B, v⁆ = (∑ i, B i i * (m i : ℂ)) • v := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single B]
  rw [sum_lie, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_lie, Finset.sum_eq_single i]
  · rw [single_eq_smul_one, smul_lie, hv, smul_smul]
  · intro j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · rw [show B i j = 0 from hB h, Matrix.single_zero, zero_lie]
    · rw [single_eq_smul_one, smul_lie, hkill i j h, smul_zero]
  · simp

private theorem strictLower_le_iSup_diagonal (a : ι → ℝ) :
    (strictLower (ι := ι)).toSubmodule ≤
      ⨆ ij : {ij : ι × ι // ij.2 < ij.1},
        (LieModule.toEnd ℂ L L (diagonal (fun i ↦ (a i : ℂ)))).eigenspace
          (-((a ij.val.2 : ℂ) - (a ij.val.1 : ℂ))) := by
  intro X hX
  rw [Matrix.matrix_eq_sum_single X]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  by_cases h : j < i
  · apply Submodule.mem_iSup_of_mem (⟨(i, j), h⟩ : {ij : ι × ι // ij.2 < ij.1})
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅diagonal (fun i ↦ (a i : ℂ)), Matrix.single i j (X i j)⁆ = -((a j : ℂ) - (a i : ℂ)) • _
    rw [diagonal_lie_single, neg_sub]
  · have hz : X i j = 0 := hX i j (le_of_not_gt h)
    rw [hz, Matrix.single_zero]
    exact Submodule.zero_mem _

set_option backward.isDefEq.respectTransparency false in
/-- Two irreducible complex matrix Lie algebra modules with vectors
annihilated by the upper matrix units and having the same diagonal weight
are isomorphic, with the vectors corresponding.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem exists_matrixLieModuleEquiv_of_same_highestWeight
    {W : Type*} [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
    [LieModule.IsIrreducible ℂ L V] [LieModule.IsIrreducible ℂ L W]
    (a : ι → ℝ) (ha : StrictAnti a) (m : ι → ℤ) (v : V) (w : W)
    (hv : v ≠ 0) (hw : w ≠ 0)
    (hvD : ∀ i, ⁅Matrix.single i i (1 : ℂ), v⁆ = (m i : ℂ) • v)
    (hwD : ∀ i, ⁅Matrix.single i i (1 : ℂ), w⁆ = (m i : ℂ) • w)
    (hvU : ∀ i j : ι, i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0)
    (hwU : ∀ i j : ι, i < j → ⁅Matrix.single i j (1 : ℂ), w⁆ = 0) :
    ∃ e : V ≃ₗ⁅ℂ,L⁆ W, e v = w := by
  let α (ij : {ij : ι × ι // ij.2 < ij.1}) : ℂ :=
    (a ij.val.2 : ℂ) - (a ij.val.1 : ℂ)
  have hα (ij : {ij : ι × ι // ij.2 < ij.1}) : 0 < (α ij).re := by
    simpa [α, Complex.sub_re] using sub_pos.mpr (ha ij.property)
  refine exists_lieModuleEquiv_of_same_highestWeight strictLower upper strictLower_sup_upper
    _ α hα (strictLower_le_iSup_diagonal a) _ v w hv hw
    (diagonal_lie_of_diagonalWeight a m v hvD) (diagonal_lie_of_diagonalWeight a m w hwD) ?_
  intro B hB
  exact ⟨∑ i, B i i * (m i : ℂ), upper_lie_of_diagonalWeight m v hvD hvU B hB,
    upper_lie_of_diagonalWeight m w hwD hwU B hB⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
private theorem diagonalWeight_le_one_of_no_positive_shift
    [Module.Finite ℂ V] [LieModule.IsIrreducible ℂ L V]
    (a : ι → ℝ) (ha : StrictAnti a)
    (hlevel : ∀ (w : ι → ℤ) (x : V), x ≠ 0 →
      (∀ k, ⁅Matrix.single k k (1 : ℂ), x⁆ = (w k : ℂ) • x) →
        (∀ k, |w k| ≤ 2) ∧ ∀ k l, |w k - w l| ≤ 2)
    (m : ι → ℤ) (hshift : ∀ i j : ι, i < j →
      let w := m + Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ)
      ¬ ((∀ k, |w k| ≤ 2) ∧ ∀ k l, |w k - w l| ≤ 2)) :
    Module.finrank ℂ (⨅ i, (LieModule.toEnd ℂ L V (Matrix.single i i (1 : ℂ))).eigenspace
      (m i : ℂ) : Submodule ℂ V) ≤ 1 := by
  let W := ⨅ i, (LieModule.toEnd ℂ L V (Matrix.single i i (1 : ℂ))).eigenspace (m i : ℂ)
  change Module.finrank ℂ W ≤ 1
  by_cases hW : W = ⊥
  · rw [hW, finrank_bot]
    exact Nat.zero_le 1
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have he (x : V) (hx : x ∈ W) (k : ι) : ⁅Matrix.single k k (1 : ℂ), x⁆ = (m k : ℂ) • x :=
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hx k)
  have hkill (i j : ι) (hij : i < j) : ⁅Matrix.single i j (1 : ℂ), v⁆ = 0 := by
    by_contra hv'
    exact hshift i j hij (hlevel _ _ hv' (matrixSingle_lie_of_diagonalWeight m v (he v hv) i j))
  let H : L := diagonal (fun i ↦ (a i : ℂ))
  let z : ℂ := ∑ i, (a i : ℂ) * (m i : ℂ)
  have hH (x : V) (hx : x ∈ W) : ⁅H, x⁆ = z • x :=
    diagonal_lie_of_diagonalWeight a m x (he x hx)
  have hb (B : L) (hB : B ∈ (upper (ι := ι))) : ∃ c : ℂ, ⁅B, v⁆ = c • v :=
    ⟨_, upper_lie_of_diagonalWeight m v (he v hv) hkill B hB⟩
  let J := {ij : ι × ι // ij.2 < ij.1}
  let α (ij : J) : ℂ := (a ij.val.2 : ℂ) - (a ij.val.1 : ℂ)
  have hα (ij : J) : 0 < (α ij).re := by
    simpa [α, Complex.sub_re] using sub_pos.mpr (ha ij.property)
  have hn : (strictLower (ι := ι)).toSubmodule ≤
      ⨆ ij : J, (LieModule.toEnd ℂ L L H).eigenspace (-α ij) := strictLower_le_iSup_diagonal a
  have hline := eigenspace_eq_span_singleton_of_negative_generation strictLower upper
    strictLower_sup_upper H α hα hn z v hv0 (hH v hv) hb
  have hle : W ≤ (LieModule.toEnd ℂ L V H).eigenspace z := fun x hx ↦
    Module.End.mem_eigenspace_iff.mpr (hH x hx)
  rw [hline] at hle
  exact (Submodule.finrank_mono hle).trans (finrank_span_singleton hv0).le

/-- For an irreducible matrix Lie algebra module satisfying the type C phase
bounds on every simultaneous integral diagonal weight, a nonzero weight with
entries zero or two in decreasing order has a one-dimensional weight space.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem typeC_finrank_diagonalWeight_le_one_of_positive_support
    [Module.Finite ℂ V] [LieModule.IsIrreducible ℂ L V]
    (a : ι → ℝ) (ha : StrictAnti a)
    (hlevel : ∀ (w : ι → ℤ) (x : V), x ≠ 0 →
      (∀ k, ⁅Matrix.single k k (1 : ℂ), x⁆ = (w k : ℂ) • x) →
        (∀ k, |w k| ≤ 2) ∧ ∀ k l, |w k - w l| ≤ 2)
    (m : ι → ℤ) (hm : ∀ k, m k = 0 ∨ m k = 2) (hpos : ∃ k, m k = 2)
    (horder : Antitone m) :
    Module.finrank ℂ (⨅ i, (LieModule.toEnd ℂ L V (Matrix.single i i (1 : ℂ))).eigenspace
      (m i : ℂ) : Submodule ℂ V) ≤ 1 :=
  diagonalWeight_le_one_of_no_positive_shift a ha hlevel m fun i j hij ↦
    typeC_positiveRootShift_violates_phaseLevel m hm hpos i j hij.ne (horder hij.le)

/-- A nonzero decreasing weight with entries zero or minus two has a
one-dimensional weight space under the same bounds.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem typeC_finrank_diagonalWeight_le_one_of_negative_support
    [Module.Finite ℂ V] [LieModule.IsIrreducible ℂ L V]
    (a : ι → ℝ) (ha : StrictAnti a)
    (hlevel : ∀ (w : ι → ℤ) (x : V), x ≠ 0 →
      (∀ k, ⁅Matrix.single k k (1 : ℂ), x⁆ = (w k : ℂ) • x) →
        (∀ k, |w k| ≤ 2) ∧ ∀ k l, |w k - w l| ≤ 2)
    (m : ι → ℤ) (hm : ∀ k, m k = 0 ∨ m k = -2) (hneg : ∃ k, m k = -2)
    (horder : Antitone m) :
    Module.finrank ℂ (⨅ i, (LieModule.toEnd ℂ L V (Matrix.single i i (1 : ℂ))).eigenspace
      (m i : ℂ) : Submodule ℂ V) ≤ 1 := by
  apply diagonalWeight_le_one_of_no_positive_shift a ha hlevel m
  intro i j hij
  let w := m + Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ)
  change ¬ ((∀ k, |w k| ≤ 2) ∧ ∀ k l, |w k - w l| ≤ 2)
  have he : -w = -m + Pi.single j (1 : ℤ) - Pi.single i (1 : ℤ) := by
    funext k
    simp only [w, Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
    ring
  have hp := typeC_positiveRootShift_violates_phaseLevel (-m)
    (fun k ↦ by rcases hm k with h | h <;> simp [h])
    (by obtain ⟨k, hk⟩ := hneg; exact ⟨k, by simp [hk]⟩)
    j i hij.ne.symm (neg_le_neg (horder hij.le))
  dsimp only at hp
  rw [← he] at hp
  simpa only [Pi.neg_apply, abs_neg, neg_sub_neg, abs_sub_comm] using hp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- For a decreasing real diagonal direction, the highest weight gives an
upper bound on the real parts of all eigenvalues in that direction. -/
theorem matrix_diagonal_eigenvalue_re_le_of_highestWeight
    [LieModule.IsIrreducible ℂ L V]
    (a : ι → ℝ) (ha : Antitone a) (m : ι → ℤ) (v : V) (hv : v ≠ 0)
    (hD : ∀ i, ⁅Matrix.single i i (1 : ℂ), v⁆ = (m i : ℂ) • v)
    (hU : ∀ i j : ι, i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0)
    (u : ℂ)
    (hu : (LieModule.toEnd ℂ L V (Matrix.diagonal (fun i ↦ (a i : ℂ)))).HasEigenvalue u) :
    u.re ≤ (∑ i, (a i : ℂ) * (m i : ℂ)).re := by
  let H : L := diagonal (fun i ↦ (a i : ℂ))
  let T := LieModule.toEnd ℂ L V H
  let z : ℂ := ∑ i, (a i : ℂ) * (m i : ℂ)
  let S := ⨆ t ∈ {t : ℂ | t.re ≤ z.re}, T.eigenspace t
  let J := {ij : ι × ι // ij.2 < ij.1}
  let α (ij : J) : ℂ := (a ij.val.2 : ℂ) - (a ij.val.1 : ℂ)
  have hα (ij : J) : 0 ≤ (α ij).re := by
    simpa [α, Complex.sub_re] using sub_nonneg.mpr (ha ij.property.le)
  have hvS : v ∈ S := Submodule.mem_iSup_of_mem z
    (Submodule.mem_iSup_of_mem (show z ∈ {t : ℂ | t.re ≤ z.re} by change z.re ≤ z.re; exact le_rfl)
      (Module.End.mem_eigenspace_iff.mpr
      (diagonal_lie_of_diagonalWeight a m v hD)))
  have hl (j : J) (Y : L)
      (hY : Y ∈ (LieModule.toEnd ℂ L L H).eigenspace (-α j)) :
      ∀ w ∈ S, ⁅Y, w⁆ ∈ S := by
    suffices h : S ≤ S.comap (LieModule.toEnd ℂ L V Y) from fun w hw ↦ h hw
    apply iSup_le
    intro t
    apply iSup_le
    intro ht w hw
    have hx := Module.End.mem_eigenspace_iff.mp hY
    have hy := Module.End.mem_eigenspace_iff.mp hw
    change ⁅H, Y⁆ = (-α j) • Y at hx
    change ⁅H, w⁆ = t • w at hy
    change ⁅Y, w⁆ ∈ S
    have hle : (t - α j).re ≤ z.re := by
      change t.re ≤ z.re at ht
      rw [Complex.sub_re]
      linarith [hα j]
    refine Submodule.mem_iSup_of_mem (t - α j)
      (Submodule.mem_iSup_of_mem hle (Module.End.mem_eigenspace_iff.mpr ?_))
    change ⁅H, ⁅Y, w⁆⁆ = (t - α j) • ⁅Y, w⁆
    rw [leibniz_lie, hx, hy, smul_lie, lie_smul]
    module
  let A : Submodule ℂ L :=
    { carrier := {Y | ∀ w ∈ S, ⁅Y, w⁆ ∈ S}
      zero_mem' := by intro w _; simpa only [zero_lie] using S.zero_mem
      add_mem' := by intro Y Y' hY hY' w hw; rw [add_lie]; exact S.add_mem (hY w hw) (hY' w hw)
      smul_mem' := by intro c Y hY w hw; rw [smul_lie]; exact S.smul_mem c (hY w hw) }
  have hA : (strictLower (ι := ι)).toSubmodule ≤ A :=
    (strictLower_le_iSup_diagonal a).trans (iSup_le fun j Y hY ↦ hl j Y hY)
  let S' : LieSubmodule ℂ (strictLower (ι := ι)) V :=
    { S with lie_mem := fun {Y w} hw ↦ hA Y.property w hw }
  have hle : (LieSubmodule.lieSpan ℂ (strictLower (ι := ι)) ({v} : Set V)).toSubmodule ≤ S :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr (show v ∈ S' from hvS))
  have heigen (Y : L) (hY : Y ∈ upper (ι := ι)) : ∃ b : ℂ, ⁅Y, v⁆ = b • v :=
    ⟨_, upper_lie_of_diagonalWeight m v hD hU Y hY⟩
  have htop := lieSpan_eq_top_of_complementary_eigenvector strictLower upper strictLower_sup_upper
    v hv heigen
  rw [htop] at hle
  obtain ⟨w, hw⟩ := hu.exists_hasEigenvector
  by_contra hn
  have hd : Disjoint (T.eigenspace u) S :=
    T.eigenspaces_iSupIndep.disjoint_biSup hn
  exact hw.2 (Submodule.disjoint_def.mp hd w hw.1 (hle Submodule.mem_top))

end Langlands.RealCoveringGroups

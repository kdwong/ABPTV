import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Group

/-! # Matrix support for the opposite root subgroups -/

open Matrix

namespace Langlands.RealCoveringGroups

section MatrixSupport

variable {κ k O : Type*} [Fintype κ] [Field k] [LinearOrder O]

private theorem zero_mul_entry_of_le
    (w : κ → O) {A B : Matrix κ κ k}
    (hA : ∀ i j, w i ≤ w j → A i j = 0)
    (hB : ∀ i j, w i ≤ w j → B i j = 0)
    {i j : κ} (h : w i ≤ w j) : (A * B) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rcases le_total (w i) (w a) with ha | ha
  · rw [hA _ _ ha, zero_mul]
  · rw [hB _ _ (ha.trans h), mul_zero]

variable [DecidableEq κ]

/-- The condition that a matrix differs from the identity only in entries
strictly raising the weight is preserved by multiplication. -/
theorem mul_apply_eq_one_apply_of_weight_le
    (w : κ → O) {A B : Matrix κ κ k}
    (hA : ∀ i j, w i ≤ w j → A i j = (1 : Matrix κ κ k) i j)
    (hB : ∀ i j, w i ≤ w j → B i j = (1 : Matrix κ κ k) i j)
    {i j : κ} (h : w i ≤ w j) : (A * B) i j = (1 : Matrix κ κ k) i j := by
  let X := A - 1
  let Y := B - 1
  have hX (a b : κ) (hab : w a ≤ w b) : X a b = 0 := by
    change A a b - (1 : Matrix κ κ k) a b = 0
    rw [hA _ _ hab, sub_self]
  have hY (a b : κ) (hab : w a ≤ w b) : Y a b = 0 := by
    change B a b - (1 : Matrix κ κ k) a b = 0
    rw [hB _ _ hab, sub_self]
  have he : (1 + X) * (1 + Y) = 1 + X + Y + X * Y := by
    simp only [mul_add, add_mul, one_mul, mul_one, add_assoc]
  have hAX : 1 + X = A := by rw [add_comm, show X = A - 1 from rfl, sub_add_cancel]
  have hBY : 1 + Y = B := by rw [add_comm, show Y = B - 1 from rfl, sub_add_cancel]
  rw [hAX, hBY] at he
  rw [he]
  simp only [Matrix.add_apply, hA _ _ h, hY _ _ h, zero_mul_entry_of_le w hX hY h, add_zero]

/-- The finite exponential of a nilpotent matrix with strictly raising
entries differs from the identity only in strictly raising entries. -/
theorem nilpotent_exp_apply_eq_one_apply_of_weight_le [Algebra ℚ k]
    (w : κ → O) {A : Matrix κ κ k} (hn : IsNilpotent A)
    (hA : ∀ i j, w i ≤ w j → A i j = 0)
    {i j : κ} (h : w i ≤ w j) :
    IsNilpotent.exp A i j = (1 : Matrix κ κ k) i j := by
  have hpow (m : ℕ) : ∀ a b, w a ≤ w b → (A ^ (m + 1)) a b = 0 := by
    induction m with
    | zero => simpa only [zero_add, pow_one] using hA
    | succ m ih =>
      simpa only [pow_succ (n := m + 1)] using fun a b hab ↦
        zero_mul_entry_of_le w ih hA (i := a) (j := b) hab
  obtain ⟨m, hm⟩ := hn
  have hm' : A ^ (m + 1) = 0 := by rw [pow_succ, hm, zero_mul]
  rw [IsNilpotent.exp_eq_sum hm']
  rw [Finset.sum_range_succ']
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
  have hs : ∑ x ∈ Finset.range m, (((x + 1).factorial : ℚ)⁻¹) •
      (A ^ (x + 1)) i j = 0 := by
    exact Finset.sum_eq_zero fun x _ ↦ by rw [hpow _ _ _ h, smul_zero]
  rw [hs, zero_add]
  simp

/-- If a diagonal matrix has distinct entries at two positions, any matrix
commuting with it has zero entry at the corresponding pair. -/
theorem apply_eq_zero_of_commute_diagonal
    {A : Matrix κ κ k} {d : κ → k} (hc : Commute (diagonal d) A)
    {i j : κ} (h : d i ≠ d j) : A i j = 0 := by
  have he := congrArg (fun M : Matrix κ κ k ↦ M i j) hc.eq
  simp only [diagonal_mul, mul_diagonal] at he
  exact (mul_eq_zero.mp (show (d i - d j) * A i j = 0 by
    rw [sub_mul, mul_comm (d j), he, sub_self])).resolve_left (sub_ne_zero.mpr h)

/-- In a diagonal basis, an adjoint eigenvector of positive weight
has strictly raising entries. -/
theorem apply_eq_zero_of_diagonal_commutator_eq_smul
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Algebra F k]
    (w : κ → F) {A : Matrix κ κ k} {c : F} (hc : 0 < c)
    (hA : diagonal (algebraMap F k ∘ w) * A - A * diagonal (algebraMap F k ∘ w) = c • A)
    {i j : κ} (h : w i ≤ w j) : A i j = 0 := by
  have hne : algebraMap F k (w i - w j - c) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F k).injective).mpr
      (sub_ne_zero.mpr (ne_of_lt ((sub_nonpos.mpr h).trans_lt hc)))
  have he := congrArg (fun M : Matrix κ κ k ↦ M i j) hA
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply,
    Algebra.smul_def, Function.comp_apply] at he
  exact (mul_eq_zero.mp (show algebraMap F k (w i - w j - c) * A i j = 0 by
    rw [map_sub, map_sub, sub_mul, sub_mul, mul_comm (algebraMap F k (w j)), he, sub_self])).resolve_left hne

/-- The finite exponentials of a nilpotent adjoint eigenvector have the
opposite entry conditions according to the sign of its eigenvalue. -/
theorem nilpotent_exp_smul_opposite_weight_support
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Algebra F k] [Algebra ℚ k]
    (w : κ → F) {A : Matrix κ κ k} (hn : IsNilpotent A) {c : F}
    (hA : diagonal (algebraMap F k ∘ w) * A - A * diagonal (algebraMap F k ∘ w) = c • A) :
    (0 < c → ∀ (t : k) i j, w i ≤ w j →
      IsNilpotent.exp (t • A) i j = (1 : Matrix κ κ k) i j) ∧
    (c < 0 → ∀ (t : k) i j, w j ≤ w i →
      IsNilpotent.exp (t • A) i j = (1 : Matrix κ κ k) i j) := by
  have hpos (v : κ → F) (a : F) (ha : 0 < a)
      (he : diagonal (algebraMap F k ∘ v) * A - A * diagonal (algebraMap F k ∘ v) = a • A)
      (t : k) (i j : κ) (hij : v i ≤ v j) :
      IsNilpotent.exp (t • A) i j = (1 : Matrix κ κ k) i j := by
    apply nilpotent_exp_apply_eq_one_apply_of_weight_le v (hn.smul t) _ hij
    intro p q hpq
    rw [Matrix.smul_apply, apply_eq_zero_of_diagonal_commutator_eq_smul v ha he hpq, smul_zero]
  refine ⟨fun hc ↦ hpos w c hc hA, ?_⟩
  intro hc t i j hij
  let v (i : κ) := -w i
  have hv : diagonal (algebraMap F k ∘ v) = -diagonal (algebraMap F k ∘ w) := by
    ext p q
    by_cases hpq : p = q
    · subst q
      simp [v]
    · simp [Matrix.diagonal_apply_ne _ hpq]
  have he : diagonal (algebraMap F k ∘ v) * A - A * diagonal (algebraMap F k ∘ v) =
      (-c) • A := by
    calc
      _ = -(diagonal (algebraMap F k ∘ w) * A - A * diagonal (algebraMap F k ∘ w)) := by
        rw [hv, neg_mul, mul_neg]
        abel
      _ = _ := by rw [hA, neg_smul]
  exact hpos v (-c) (neg_pos.mpr hc) he t i j (neg_le_neg hij)

variable {H : Type*} [Group H] (ρ : H →* (Matrix κ κ k)ˣ)

/-- The entry condition for a collection of matrices that is closed under
inversion passes to the subgroup it generates. -/
theorem closure_apply_eq_one_apply_of_weight_le
    (w : κ → O) {S : Set H} (hInv : ∀ x ∈ S, x⁻¹ ∈ S)
    (hS : ∀ x ∈ S, ∀ i j, w i ≤ w j → (ρ x : Matrix κ κ k) i j = (1 : Matrix κ κ k) i j)
    {x : H} (hx : x ∈ Subgroup.closure S) {i j : κ} (h : w i ≤ w j) :
    (ρ x : Matrix κ κ k) i j = (1 : Matrix κ κ k) i j := by
  refine Subgroup.closure_induction'' (p := fun g _ ↦
    ∀ i j, w i ≤ w j → (ρ g : Matrix κ κ k) i j = (1 : Matrix κ κ k) i j)
    hS (fun a ha ↦ hS a⁻¹ (hInv a ha)) (by simp) ?_ hx i j h
  intro a b _ _ ha hb i' j' hij
  rw [map_mul, Units.val_mul]
  exact mul_apply_eq_one_apply_of_weight_le w ha hb hij

/-- A matrix that is the identity outside its strictly raising entries
and commutes with the diagonal torus is the identity if the torus
separates every two distinct weights. -/
theorem eq_one_of_commute_of_weight_le (hρ : Function.Injective ρ)
    (w : κ → O) (T : Subgroup H)
    (hdiag : ∀ t ∈ T, ∃ d : κ → k, (ρ t : Matrix κ κ k) = diagonal d)
    (hsep : ∀ i j, w i ≠ w j → ∃ t ∈ T, (ρ t : Matrix κ κ k) i i ≠ (ρ t : Matrix κ κ k) j j)
    {u : H} (hu : ∀ i j, w i ≤ w j → (ρ u : Matrix κ κ k) i j = (1 : Matrix κ κ k) i j)
    (hc : ∀ t ∈ T, Commute t u) : u = 1 := by
  apply hρ
  apply Units.ext
  rw [map_one, Units.val_one]
  ext i j
  by_cases h : w i ≤ w j
  · exact hu _ _ h
  · have hw : w i ≠ w j := ne_of_gt (lt_of_not_ge h)
    have hij : i ≠ j := fun he ↦ hw (congrArg w he)
    obtain ⟨t, ht, htd⟩ := hsep i j hw
    obtain ⟨d, hd⟩ := hdiag t ht
    have hm : Commute (diagonal d) (ρ u : Matrix κ κ k) := by
      rw [← hd]
      exact ((hc t ht).map ρ).map (Units.coeHom (Matrix κ κ k))
    rw [hd, diagonal_apply_eq, diagonal_apply_eq] at htd
    rw [apply_eq_zero_of_commute_diagonal hm htd, one_apply_ne hij]

/-- One may adjoin all torus conjugates of the root curves before generating
the positive subgroup. This supplies torus normalization while retaining
the entry condition. A normalizer element preserving the original set
of generators then preserves the resulting subgroup. -/
theorem exists_normalized_subgroup_of_matrix_support
    (w : κ → O) (T : Subgroup H) (S : Set H)
    (hdiag : ∀ t ∈ T, ∃ d : κ → k, (ρ t : Matrix κ κ k) = diagonal d)
    (hInv : ∀ x ∈ S, x⁻¹ ∈ S)
    (hS : ∀ x ∈ S, ∀ i j, w i ≤ w j → (ρ x : Matrix κ κ k) i j = (1 : Matrix κ κ k) i j) :
    ∃ U : Subgroup H,
      S ⊆ U ∧ T ≤ Subgroup.normalizer (U : Set H) ∧
      Subgroup.normalizer (T : Set H) ⊓ Subgroup.normalizer S ≤
        Subgroup.normalizer (U : Set H) ∧
      ∀ u ∈ U, ∀ i j, w i ≤ w j → (ρ u : Matrix κ κ k) i j = (1 : Matrix κ κ k) i j := by
  let C : Set H := {x | ∃ t ∈ T, ∃ s ∈ S, x = t * s * t⁻¹}
  refine ⟨Subgroup.closure C, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact Subgroup.subset_closure ⟨1, T.one_mem, s, hs, by simp⟩
  · apply (Subgroup.le_normalizer_closure_iff).mpr
    rintro t ht _ ⟨a, ha, s, hs, rfl⟩
    exact Subgroup.subset_closure ⟨t * a, T.mul_mem ht ha, s, hs, by group⟩
  · apply (Subgroup.le_normalizer_closure_iff).mpr
    rintro n hn _ ⟨a, ha, s, hs, rfl⟩
    have hnT : n ∈ Subgroup.normalizer (T : Set H) := hn.1
    have hnS : n ∈ Subgroup.normalizer S := hn.2
    have hns : n * s * n⁻¹ ∈ S := (Subgroup.mem_set_normalizer_iff.mp hnS s).mp hs
    refine Subgroup.subset_closure ⟨n * a * n⁻¹,
      (Subgroup.mem_normalizer_iff.mp hnT a).mp ha,
      n * s * n⁻¹, hns, by group⟩
  · have hCInv : ∀ x ∈ C, x⁻¹ ∈ C := by
      rintro _ ⟨t, ht, s, hs, rfl⟩
      exact ⟨t, ht, s⁻¹, hInv s hs, by group⟩
    have hC : ∀ x ∈ C, ∀ i j, w i ≤ w j →
        (ρ x : Matrix κ κ k) i j = (1 : Matrix κ κ k) i j := by
      rintro _ ⟨t, ht, s, hs, rfl⟩ i j hij
      obtain ⟨a, ha⟩ := hdiag t ht
      obtain ⟨b, hb⟩ := hdiag t⁻¹ (T.inv_mem ht)
      have h1 : diagonal a * diagonal b = (1 : Matrix κ κ k) := by
        rw [← ha, ← hb, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul, ha, hb,
        Matrix.mul_diagonal, Matrix.diagonal_mul, hS s hs i j hij]
      by_cases he : i = j
      · subst j
        simpa only [Matrix.mul_diagonal, diagonal_apply_eq, one_apply_eq, mul_one] using
          congrArg (fun M : Matrix κ κ k ↦ M i i) h1
      · rw [Matrix.one_apply_ne he, mul_zero, zero_mul]
    exact fun _ hu _ _ h ↦ closure_apply_eq_one_apply_of_weight_le ρ w hCInv hC hu h

end MatrixSupport

end Langlands.RealCoveringGroups

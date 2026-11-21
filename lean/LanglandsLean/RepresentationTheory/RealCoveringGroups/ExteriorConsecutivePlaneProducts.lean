import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

/-! # Ordered products of the consecutive coordinate-plane pairs -/

noncomputable section

namespace Langlands.RealCoveringGroups

theorem list_ofFn_val_eq_range_map {A : Type*} (f : ℕ → A) (m : ℕ) :
    (List.ofFn fun i : Fin m ↦ f i.val) = (List.range m).map f := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem_ofFn, List.getElem_range]

theorem orderedPairProduct {A : Type*} [Monoid A] (f : ℕ → A) (m : ℕ) :
    ((List.range (2 * m)).map f).prod =
      ((List.range m).map fun i ↦ f (2 * i) * f (2 * i + 1)).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.range_succ (n := 2 * m + 1),
      List.range_succ (n := 2 * m), List.range_succ (n := m)]
    simp [ih, mul_assoc]

/-- The Hodge phase for the positive highest weight, in the matrix plane
convention with upper-right entry $\sin t$. -/
def typeDExteriorSpinHodgePhase (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k.choose 2 * Complex.I ^ k

theorem typeDExteriorSpinHodgePhase_ne_zero (k : ℕ) : typeDExteriorSpinHodgePhase k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ Complex.I_ne_zero)

theorem typeDExteriorSpinHodgePhase_sq (k : ℕ) :
    typeDExteriorSpinHodgePhase k * typeDExteriorSpinHodgePhase k = (-1 : ℂ) ^ k := by
  unfold typeDExteriorSpinHodgePhase
  rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, Complex.I_mul_I]
  norm_num

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private theorem listProduct_mul_anticommute (x : A) (l : List A)
    (h : ∀ y ∈ l, y * x = -(x * y)) :
    l.prod * x = (-1 : R) ^ l.length • (x * l.prod) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.prod_cons, List.length_cons, mul_assoc,
      ih (fun z hz ↦ h z (List.mem_cons_of_mem _ hz)), mul_smul_comm, ← mul_assoc,
      h y List.mem_cons_self, neg_mul, smul_neg, mul_assoc, ← neg_smul, pow_succ, mul_neg_one]

/-- If all exterior generators from distinct planes anticommute, then
the products in the two column orders differ from the product in the
consecutive-plane order by $(-1)^{\binom{k}{2}}$. -/
theorem listProduct_interleave_of_anticommute (l : List (A × A))
    (h : l.Pairwise (fun x y ↦ y.1 * x.2 = -(x.2 * y.1))) :
    (l.map Prod.fst).prod * (l.map Prod.snd).prod =
      (-1 : R) ^ l.length.choose 2 • (l.map (fun x ↦ x.1 * x.2)).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    have hc := listProduct_mul_anticommute (R := R) x.2 (l.map Prod.fst) (by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      exact h.1 p hp)
    simp only [List.length_map] at hc
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    calc
      _ = x.1 * (((l.map Prod.fst).prod * x.2) * (l.map Prod.snd).prod) := by simp only [mul_assoc]
      _ = (-1 : R) ^ l.length • ((x.1 * x.2) * ((l.map Prod.fst).prod * (l.map Prod.snd).prod)) := by
        rw [hc, smul_mul_assoc, mul_smul_comm]
        simp only [mul_assoc]
      _ = _ := by
        rw [ih h.2, mul_smul_comm, smul_smul, Nat.choose_succ_succ', Nat.choose_one_right,
          pow_add, mul_comm ((-1 : R) ^ l.length)]

end Langlands.RealCoveringGroups

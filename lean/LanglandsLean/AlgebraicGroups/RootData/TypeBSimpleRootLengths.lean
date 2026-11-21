import TauCeti.LinearAlgebra.RootSystem.DynkinType
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# The short simple root in a type B base

The oriented double edge identifies the last simple root as the unique
short simple root. Its Cartan column is even, and reflection induction
extends this parity to its pairing with every root.
-/

open RootPairing

namespace Langlands.RootData

private theorem typeB_cartan_adjacent {r : ℕ} (i j : Fin r) (h : (i : ℕ) + 1 = (j : ℕ)) :
    CartanMatrix.B r i j = (if (j : ℕ) = r - 1 then -2 else -1) ∧
    CartanMatrix.B r j i = -1 := by
  have hij : i ≠ j := by
    rintro rfl
    omega
  have hji : (j : ℕ) + 1 ≠ (i : ℕ) := by omega
  simp only [CartanMatrix.B, Matrix.of_apply, if_neg hij, if_neg (Ne.symm hij), if_pos h,
    if_neg hji, and_self]

private theorem typeB_simple_lengths {n : ℕ} (ℓ : Fin (n + 2) → ℤ)
    (h : ∀ i j, CartanMatrix.B (n + 2) i j * ℓ j = CartanMatrix.B (n + 2) j i * ℓ i) :
    ∀ i : Fin (n + 2), i ≠ Fin.last (n + 1) → ℓ i = 2 * ℓ (Fin.last (n + 1)) := by
  let p : Fin (n + 2) := ⟨n, by omega⟩
  let q : Fin (n + 2) := Fin.last (n + 1)
  have hp : ℓ p = 2 * ℓ q := by
    have he := h p q
    obtain ⟨h₁, h₂⟩ := typeB_cartan_adjacent p q rfl
    rw [h₁, h₂, if_pos (show (q : ℕ) = n + 2 - 1 from rfl)] at he
    omega
  have hlong (k : ℕ) (hk : k ≤ n) : ℓ ⟨k, by omega⟩ = ℓ 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let i : Fin (n + 2) := ⟨k, by omega⟩
      let j : Fin (n + 2) := ⟨k + 1, by omega⟩
      have he := h i j
      obtain ⟨h₁, h₂⟩ := typeB_cartan_adjacent i j rfl
      have hj : (j : ℕ) ≠ n + 2 - 1 := by
        change k + 1 ≠ n + 2 - 1
        omega
      rw [h₁, h₂, if_neg hj] at he
      have hℓ : ℓ j = ℓ i := by omega
      exact hℓ.trans (ih (by omega))
  intro i hi
  have hne : (i : ℕ) ≠ n + 1 := fun h ↦ hi (Fin.ext h)
  have hil : (i : ℕ) ≤ n := by omega
  obtain ⟨i, hi'⟩ := i
  exact (hlong i hil).trans ((hlong n le_rfl).symm.trans hp)

/-- A type B base can be ordered so that its final simple root is the
unique simple root of nonmaximal length and its coroot has even pairing
with every root.

Blueprint: root_data.type_b_simple_root_lengths
-/
theorem exists_typeB_simpleCoordinates_of_hasCartanType
    {ι V N : Type*} [Finite ι] [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ V N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) {n : ℕ} (ht : TauCeti.HasCartanType P b (.B (n + 2)))
    (B : P.RootPositiveForm ℤ) :
    ∃ s : Fin (n + 2) ≃ b.support,
      (∀ i j, P.pairingIn ℤ (s i).val (s j).val = CartanMatrix.B (n + 2) i j) ∧
      (∀ i, (∀ j : ι, B.rootLength j ≤ B.rootLength (s i).val) ↔ i ≠ Fin.last (n + 1)) ∧
      ∀ j : ι, Even (P.pairingIn ℤ j (s (Fin.last (n + 1))).val) := by
  classical
  obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff b (.B (n + 2))).mp ht
  change b.support ≃ Fin (n + 2) at e
  let s : Fin (n + 2) ≃ b.support := e.symm
  have hpair (i j : Fin (n + 2)) :
      P.pairingIn ℤ (s i).val (s j).val = CartanMatrix.B (n + 2) i j := by
    have h := he (s i) (s j)
    change P.pairingIn ℤ (s i).val (s j).val = CartanMatrix.B (n + 2) (e (s i)) (e (s j)) at h
    rw [show e (s i) = i from e.apply_symm_apply i,
      show e (s j) = j from e.apply_symm_apply j] at h
    exact h
  let ℓ (i : Fin (n + 2)) := B.rootLength (s i).val
  have hℓ (i j : Fin (n + 2)) :
      CartanMatrix.B (n + 2) i j * ℓ j = CartanMatrix.B (n + 2) j i * ℓ i := by
    have he := (B.pairingIn_mul_eq_pairingIn_mul_swap (s i).val (s j).val).symm
    simpa only [hpair, ℓ] using he
  let q := Fin.last (n + 1)
  have hpos : 0 < ℓ q := B.rootLength_pos _
  refine ⟨s, hpair, ?_, ?_⟩
  · intro i
    constructor
    · intro h hi
      subst i
      have hne : (0 : Fin (n + 2)) ≠ q := by
        intro h
        have he := congrArg Fin.val h
        change 0 = n + 1 at he
        omega
      have hlen := typeB_simple_lengths ℓ hℓ 0 hne
      change ℓ 0 = 2 * ℓ q at hlen
      have he := h (s 0).val
      change ℓ 0 ≤ ℓ q at he
      omega
    · intro hi j
      obtain ⟨k, hk, hl⟩ := B.exists_mem_support_rootLength_eq b j
      let t := e ⟨k, hk⟩
      have hst : s t = ⟨k, hk⟩ := e.symm_apply_apply _
      rw [hl, ← show (s t).val = k from congrArg Subtype.val hst]
      change ℓ t ≤ ℓ i
      rw [typeB_simple_lengths ℓ hℓ i hi]
      by_cases ht : t = q
      · rw [ht]
        change ℓ q ≤ 2 * ℓ q
        omega
      · rw [typeB_simple_lengths ℓ hℓ t ht]
  · have hs (i : Fin (n + 2)) : Even (P.pairingIn ℤ (s i).val (s q).val) := by
      rw [hpair]
      simp only [q, CartanMatrix.B, Matrix.of_apply, Fin.val_last]
      split_ifs <;> first | decide | omega
    have hsimple (i : ι) (hi : i ∈ b.support) : Even (P.pairingIn ℤ i (s q).val) := by
      simpa only [s, Equiv.symm_apply_apply] using hs (e ⟨i, hi⟩)
    intro j
    refine b.induction_simple_reflect j (p := fun i ↦ Even (P.pairingIn ℤ i (s q).val))
      hsimple (fun i k hi hk ↦ ?_)
    have hr : P.root (P.reflectionPerm k i) =
        (1 : ℤ) • P.root i + (-P.pairingIn ℤ i k) • P.root k := by
      rw [P.root_reflectionPerm, one_smul, neg_smul, P.reflection_apply_root' ℤ, sub_eq_add_neg]
    rw [RootPairing.pairingIn_eq_add_of_root_eq_smul_add_smul (j := (s q).val) hr]
    rw [one_smul, zsmul_eq_mul]
    change Even (P.pairingIn ℤ i (s q).val + (-P.pairingIn ℤ i k) * P.pairingIn ℤ k (s q).val)
    exact hi.add ((hsimple k hk).mul_left (-P.pairingIn ℤ i k))

end Langlands.RootData

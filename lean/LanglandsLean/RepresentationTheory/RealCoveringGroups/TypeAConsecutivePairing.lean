import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! # The disjoint consecutive pairs in type A

The home node is `unitary_shimura.type_a_compact_lie_algebra`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-- The first index of the $i$th consecutive pair of the $n+1$
standard coordinates, numbered from zero.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
def typeAConsecutivePairIndex {n : ℕ} (i : Fin ((n + 1) / 2)) : Fin n := ⟨2 * i.val, by
  have hi := i.isLt
  omega⟩

/-- In even dimension the consecutive pairs enumerate all the standard
coordinates.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem exists_typeAEvenPairingEquiv (n : ℕ) (hn : 2 * ((n + 1) / 2) = n + 1) :
    let l := (n + 1) / 2
    ∃ f : (Fin l ⊕ Fin l) ≃ Fin (n + 1),
      (∀ i, f (.inl i) = (typeAConsecutivePairIndex i).castSucc) ∧
      (∀ i, f (.inr i) = (typeAConsecutivePairIndex i).succ) := by
  intro l
  let a (i : Fin l) := typeAConsecutivePairIndex (n := n) i
  let f : Fin l ⊕ Fin l → Fin (n+1) := Sum.elim (fun i ↦ (a i).castSucc) (fun i ↦ (a i).succ)
  have hfi : Function.Injective f := by
    rintro (i | i) (j | j) h
    all_goals have hval := congrArg Fin.val h
    · exact congrArg Sum.inl (Fin.ext (by
        change 2 * i.val = 2 * j.val at hval
        omega))
    · change 2 * i.val = 2 * j.val + 1 at hval
      omega
    · change 2 * i.val + 1 = 2 * j.val at hval
      omega
    · exact congrArg Sum.inr (Fin.ext (by
        change 2 * i.val + 1 = 2 * j.val + 1 at hval
        omega))
  have hcard : Fintype.card (Fin l ⊕ Fin l) = Fintype.card (Fin (n+1)) := by
    simpa only [Fintype.card_sum, Fintype.card_fin, two_mul] using hn
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi,hcard⟩),
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- In odd dimension the consecutive pairs enumerate the standard
coordinates except the last, which is the unpaired coordinate.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem exists_typeAOddPairingEquiv (n : ℕ) (hn : 2 * ((n + 1) / 2) + 1 = n + 1) :
    let l := (n + 1) / 2
    ∃ f : (Unit ⊕ (Fin l ⊕ Fin l)) ≃ Fin (n + 1),
      (∀ i, f (.inr (.inl i)) = (typeAConsecutivePairIndex i).castSucc) ∧
      (∀ i, f (.inr (.inr i)) = (typeAConsecutivePairIndex i).succ) := by
  intro l
  let a (i : Fin l) := typeAConsecutivePairIndex (n := n) i
  let f : Unit ⊕ (Fin l ⊕ Fin l) → Fin (n+1) :=
    Sum.elim (fun _ ↦ Fin.last n) (Sum.elim (fun i ↦ (a i).castSucc) (fun i ↦ (a i).succ))
  have hfi : Function.Injective f := by
    rintro (u | (i | i)) (v | (j | j)) h
    all_goals have hval := congrArg Fin.val h
    · exact congrArg Sum.inl (Subsingleton.elim u v)
    · change n = 2 * j.val at hval
      have ht := j.isLt
      dsimp only [l] at ht
      omega
    · change n = 2 * j.val + 1 at hval
      have ht := j.isLt
      dsimp only [l] at ht
      omega
    · change 2 * i.val = n at hval
      have ht := i.isLt
      dsimp only [l] at ht
      omega
    · exact congrArg (fun i : Fin l ↦ Sum.inr (Sum.inl i))
        (Fin.ext (by change 2 * i.val = 2 * j.val at hval; omega))
    · change 2 * i.val = 2 * j.val + 1 at hval
      omega
    · change 2 * i.val + 1 = n at hval
      have ht := i.isLt
      dsimp only [l] at ht
      omega
    · change 2 * i.val + 1 = 2 * j.val at hval
      omega
    · exact congrArg (fun i : Fin l ↦ Sum.inr (Sum.inr i))
        (Fin.ext (by change 2 * i.val + 1 = 2 * j.val + 1 at hval; omega))
  have hcard : Fintype.card (Unit ⊕ (Fin l ⊕ Fin l)) = Fintype.card (Fin (n+1)) := by
    simpa [Fintype.card_sum, two_mul, Nat.add_comm] using hn
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi,hcard⟩),
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Any ordered pair of distinct coordinates extends to a decomposition
into that plane and a complement of fixed cardinality.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem exists_typeA_planeIndexEquiv {J : Type*} [Fintype J]
    (p q : J) (hpq : p ≠ q) :
    ∃ e : (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J, e (.inl 0) = p ∧ e (.inl 1) = q := by
  classical
  let f : Fin 2 → J := ![p, q]
  have hf : Function.Injective f := by
    intro a b he
    fin_cases a <;> fin_cases b <;> simp_all [f, Ne.symm hpq]
  let C := (Set.range f)ᶜ
  let : DecidablePred (Set.range f) := Classical.decPred _
  let e := ((Equiv.ofInjective f hf).sumCongr (Equiv.refl C)).trans (Equiv.sumCompl (Set.range f))
  have hcard : Fintype.card C = Fintype.card J - 2 := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_fin] at h
    omega
  let d := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨((Equiv.refl (Fin 2)).sumCongr d).trans e, ?_, ?_⟩
  · change f 0 = p
    rfl
  · change f 1 = q
    rfl

end Langlands.RealCoveringGroups

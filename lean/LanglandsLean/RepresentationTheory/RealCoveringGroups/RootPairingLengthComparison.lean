import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedRootDatum
import Mathlib.Data.Real.Basic

/-!
# Root lengths and type under preservation of Cartan integers

The home entry is `unitary_shimura.associated_root_datum_and_cartan_image`.
An indexing equivalence preserving all integral root-coroot pairings preserves
canonical root lengths after scalar extension from the rationals to the reals.
This derives normalized lengths, maximality, and the type-G2 criterion without
assuming any of them. Construction of the indexing equivalence and its pairing
compatibility remains a separate original-group obligation.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {ι κ X Y U V : Type*}
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  (P : RootPairing ι ℚ X Y) (Q : RootPairing κ ℝ U V)
  [P.IsCrystallographic] [Q.IsCrystallographic]
  (e : ι ≃ κ)
  (hpair : ∀ i j, Q.pairingIn ℤ (e i) (e j) = P.pairingIn ℤ i j)

include hpair

private theorem pairing_cast_eq (i j : ι) :
    Q.pairing (e i) (e j) = (P.pairing i j : ℝ) := by
  rw [← Q.algebraMap_pairingIn ℤ, ← P.algebraMap_pairingIn ℤ, hpair]
  simp

section Finite

variable [Fintype ι] [Fintype κ]

/-- Preservation of Cartan integers preserves the canonical squared root
lengths after extension from rational to real scalars.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem rootForm_root_self_eq_cast_of_pairingIn (i : ι) :
    Q.RootForm (Q.root (e i)) (Q.root (e i)) =
      (P.RootForm (P.root i) (P.root i) : ℝ) := by
  rw [Q.rootForm_root_self, P.rootForm_root_self]
  rw [← e.sum_comp (fun k ↦ Q.pairing (e i) k * Q.pairing (e i) k)]
  simp only [pairing_cast_eq P Q e hpair, Rat.cast_sum, Rat.cast_mul]

/-- The normalized relative length of a rational root equals the actual real
root-length ratio under a Cartan-integer-preserving indexing equivalence.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem relativeRootLength_eq_real_ratio_of_pairingIn [P.IsRootSystem] (long i : ι) :
    Q.RootForm (Q.root (e i)) (Q.root (e i)) /
        Q.RootForm (Q.root (e long)) (Q.root (e long)) =
      (relativeRootLength P long i : ℝ) := by
  rw [rootForm_root_self_eq_cast_of_pairingIn P Q e hpair i,
    rootForm_root_self_eq_cast_of_pairingIn P Q e hpair long]
  simp only [relativeRootLength, Rat.cast_div]

/-- Maximal squared root length is preserved by a Cartan-integer-preserving
indexing equivalence, even when the scalar fields differ.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem maximal_root_length_iff_of_pairingIn (long : ι) :
    (∀ i, P.RootForm (P.root i) (P.root i) ≤ P.RootForm (P.root long) (P.root long)) ↔
      ∀ j, Q.RootForm (Q.root j) (Q.root j) ≤
        Q.RootForm (Q.root (e long)) (Q.root (e long)) := by
  constructor
  · intro h j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [rootForm_root_self_eq_cast_of_pairingIn P Q e hpair i,
      rootForm_root_self_eq_cast_of_pairingIn P Q e hpair long]
    exact_mod_cast h i
  · intro h i
    have hi := h (e i)
    rw [rootForm_root_self_eq_cast_of_pairingIn P Q e hpair i,
      rootForm_root_self_eq_cast_of_pairingIn P Q e hpair long] at hi
    exact_mod_cast hi

/-- Equality of all normalized lengths to one is preserved by a
Cartan-integer-preserving indexing equivalence.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem all_relativeRootLength_eq_one_iff_of_pairingIn [P.IsRootSystem] (long : ι) :
    (∀ i, relativeRootLength P long i = 1) ↔
      ∀ j, Q.RootForm (Q.root j) (Q.root j) /
        Q.RootForm (Q.root (e long)) (Q.root (e long)) = 1 := by
  constructor
  · intro h j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [relativeRootLength_eq_real_ratio_of_pairingIn P Q e hpair long i, h i]
    norm_num
  · intro h i
    have hi := h (e i)
    rw [relativeRootLength_eq_real_ratio_of_pairingIn P Q e hpair long i] at hi
    exact_mod_cast hi

end Finite

/-- Type G2 is detected by a Cartan integer equal to minus three, and therefore
is invariant under preservation of all Cartan integers.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem isG2_iff_of_pairingIn [P.IsReduced] [P.IsIrreducible]
    [Q.IsReduced] [Q.IsIrreducible] : P.IsG2 ↔ Q.IsG2 := by
  rw [P.isG2_iff, Q.isG2_iff]
  constructor
  · rintro ⟨i, j, hij⟩
    exact ⟨e i, e j, (hpair i j).trans hij⟩
  · rintro ⟨i, j, hij⟩
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    exact ⟨i, j, (hpair i j).symm.trans hij⟩

end Langlands.RealCoveringGroups
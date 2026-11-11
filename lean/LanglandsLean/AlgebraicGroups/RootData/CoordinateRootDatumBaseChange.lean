import TauCeti.LinearAlgebra.RootSystem.BaseChange.Pi
import TauCeti.LinearAlgebra.RootSystem.Isomorphism
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Field realizations of the actual integral coordinate root data

Home node: root_data.coordinate_root_datum_base_change.
The scalar extension is the existing entrywise extension, with the same
root indices, coroot indices, and transported base. No integral spanning
assertion is required. Draft: all verification remains deferred.

The reducedness argument is the argument of the private
`RootPairing.isReduced_of_abs_pairing_le_two` in Tau Ceti's
`SimplyConnectedRootDatum/NonSimplyLaced.lean`, at revision
`2b5dd6bd4220e96206255421178d4f5b51d963a0` (Apache 2.0).
It is repeated here to avoid that file's unrelated full-type assembly.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Module Set
open scoped BigOperators Classical

namespace Langlands.RootData

/-- The absolute bound of two on the original integral Cartan integers
implies reducedness of the actual integral root pairing.

Blueprint: root_data.coordinate_root_datum_base_change
-/
theorem isReduced_of_abs_pairing_le_two
    {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℤ M]
    [Module.IsTorsionFree ℤ M] [AddCommGroup N] [Module ℤ N]
    (P : RootPairing ι ℤ M N) (hbound : ∀ i j, |P.pairing i j| ≤ 2) :
    P.IsReduced := by
  constructor
  intro i j hdep
  have hprod : P.pairing i j * P.pairing j i = 4 := by
    simpa only [RootPairing.coxeterWeight] using
      (P.coxeterWeight_eq_four_iff_not_linearIndependent.mpr hdep)
  obtain ⟨hijlo, hijhi⟩ := abs_le.mp (hbound i j)
  obtain ⟨hjilo, hjihi⟩ := abs_le.mp (hbound j i)
  have hvalues : (P.pairing i j = 2 ∧ P.pairing j i = 2) ∨
      (P.pairing i j = -2 ∧ P.pairing j i = -2) := by
    interval_cases P.pairing i j <;> interval_cases P.pairing j i <;> omega
  rcases hvalues with hpos | hneg
  · exact Or.inl (congrArg P.root ((P.pairing_two_two_iff i j).mp hpos))
  · exact Or.inr ((P.pairing_neg_two_neg_two_iff i j).mp hneg)

variable {ι κ : Type*} [Finite ι] [Fintype κ]
  (K : Type*) [Field K] [CharZero K]
  (Q : RootPairing ι ℤ (κ → ℤ) (κ → ℤ))
  (hQ : ∀ x y, Q.toLinearMap x y = x ⬝ᵥ y) (b : Q.Base)

/-- Exact simple-root cardinality implies spanning in the field
extension, without claiming spanning over the original integral lattice.

Blueprint: root_data.coordinate_root_datum_base_change
-/
theorem isRootSystem_coordinateBaseChange_of_card_support
    (hcard : b.support.card = Fintype.card κ) :
    (TauCeti.rootPairingBaseChange K Q hQ).IsRootSystem := by
  classical
  let P := TauCeti.rootPairingBaseChange K Q hQ
  let d := TauCeti.rootPairingBaseChangeBase K Q hQ b
  have hc : Fintype.card d.support = finrank K (κ → K) := by
    simpa only [d, TauCeti.support_rootPairingBaseChangeBase, Fintype.card_coe,
      Module.finrank_fintype_fun_eq_card] using hcard
  have hroot : LinearIndependent K (fun i : d.support ↦ P.root i) :=
    d.linearIndepOn_root
  have hcoroot : LinearIndependent K (fun i : d.support ↦ P.coroot i) :=
    d.linearIndepOn_coroot
  have hsroot := hroot.span_eq_top_of_card_eq_finrank' hc
  have hscoroot := hcoroot.span_eq_top_of_card_eq_finrank' hc
  constructor
  · apply top_unique
    rw [← hsroot]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · apply top_unique
    rw [← hscoroot]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i, rfl⟩

/-- The actual transported base retains the original Cartan type.

Blueprint: root_data.coordinate_root_datum_base_change
-/
theorem hasCartanType_coordinateBaseChange [Q.IsCrystallographic]
    (t : TauCeti.DynkinType) (ht : TauCeti.HasCartanType Q b t) :
    TauCeti.HasCartanType (TauCeti.rootPairingBaseChange K Q hQ)
      (TauCeti.rootPairingBaseChangeBase K Q hQ b) t := by
  obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff b t).mp ht
  let d := TauCeti.rootPairingBaseChangeBase K Q hQ b
  let q := TauCeti.supportEquivRootPairingBaseChangeBase K Q hQ b
  apply (TauCeti.hasCartanType_iff d t).mpr
  refine ⟨q.trans e, fun i j ↦ ?_⟩
  rw [TauCeti.cartanMatrix_rootPairingBaseChangeBase]
  exact he (q i) (q j)

/-- The original root system is equivalent to the actual field
extension of a coordinate datum of its Cartan type. No coordinate
isomorphism is assumed in this conclusion.

Blueprint: root_data.coordinate_root_datum_base_change
-/
theorem nonempty_equiv_coordinateBaseChange_of_hasCartanType
    [Q.IsCrystallographic]
    {ι' M N : Type*} [Finite ι'] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N]
    (P : RootPairing ι' K M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (d : P.Base) (t : TauCeti.DynkinType)
    (ht : TauCeti.HasCartanType P d t) (hbt : TauCeti.HasCartanType Q b t)
    (hrank : t.rank = Fintype.card κ) (hbound : ∀ i j, |Q.pairing i j| ≤ 2) :
    Nonempty (P.Equiv (TauCeti.rootPairingBaseChange K Q hQ)) := by
  let : Q.IsReduced := isReduced_of_abs_pairing_le_two Q hbound
  let : (TauCeti.rootPairingBaseChange K Q hQ).IsReduced :=
    TauCeti.isReduced_rootPairingBaseChange K Q hQ
  let : (TauCeti.rootPairingBaseChange K Q hQ).IsRootSystem :=
    isRootSystem_coordinateBaseChange_of_card_support K Q hQ b
      (hbt.card_support.trans hrank)
  exact TauCeti.nonempty_equiv_of_hasCartanType d
    (TauCeti.rootPairingBaseChangeBase K Q hQ b) t ht
    (hasCartanType_coordinateBaseChange K Q hQ b t hbt)

end Langlands.RootData

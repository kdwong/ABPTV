import LanglandsLean.RepresentationTheory.RealCoveringGroups.TwoRowDeletionSelfDual
import Mathlib.RepresentationTheory.FDRep
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylComparison

/-! # The two-row Specht representation and its contragredient -/

noncomputable section

open Equiv

namespace Langlands.RealCoveringGroups

/-- The two-row Specht representation indexed by its second row length.
The empty second row gives the trivial representation. The positive
second row uses the deletion-kernel realization in the subset permutation
representation. -/
abbrev typeATwoRowFDRep (n : ℕ) : ℕ → FDRep ℂ (Perm (Fin (n + 1)))
  | 0 => FDRep.of (Representation.trivial ℂ (Perm (Fin (n + 1))) ℂ)
  | k + 1 => FDRep.of (twoRowDeletionKernel (ι := Fin (n + 1)) k).toRepresentation

/-- The two-row representations, including the empty second row, are
self-contragredient. -/
def typeATwoRowFDRep_selfDual (n k : ℕ) :
    Representation.Equiv (typeATwoRowFDRep n k).ρ (Representation.dual (typeATwoRowFDRep n k).ρ) := by
  cases k with
  | zero =>
    exact Representation.Equiv.mk (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ).symm
      (fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl)
  | succ k => exact twoRowDeletionKernelSelfDual (ι := Fin (n + 1)) k

section TripleSign
open Set Equiv RootPairing

variable {J : Type*} [Fintype J] [DecidableEq J]

set_option backward.isDefEq.respectTransparency false in
/-- The sign of the symmetric group on three coordinates is absent from
every permutation representation on subsets. Two of the three
coordinates have equal membership in any fixed subset. -/
theorem unsignedSubsetRepresentation_excludesTripleSign (k : ℕ) :
    ExcludesTripleSign (unsignedSubsetRepresentation (ι := J) k) := by
  intro a b c hab hac hbc v hv hw
  have hσ (σ : Perm J) (h : unsignedSubsetRepresentation k σ v = -v) :
      signedSubsetRepresentation k (SemidirectProduct.inr σ) v = -v := by
    ext S
    simp only [signedSubsetRepresentation_apply, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, subsetSign_one, one_mul]
    change v (powersetCard.map k σ.symm.toEmbedding S) = (-v) S
    exact congrFun h S
  have hswap (x y : J) :
      @Equiv.swap J (fun a b ↦ Classical.propDecidable (a = b)) x y = Equiv.swap x y :=
    congrArg (fun d : DecidableEq J ↦ @Equiv.swap J d x y) (Subsingleton.elim _ _)
  apply signedSubsetRepresentation_eq_zero_of_adjacent_swaps k b a c hac hbc v
  · rw [hswap, Equiv.swap_comm b a]; exact hσ _ hv
  · rw [hswap]; exact hσ _ hw

/-- The two-row deletion representation inherits the same sign
exclusion from the subset permutation representation. -/
theorem twoRowDeletionKernel_excludesTripleSign (k : ℕ) :
    ExcludesTripleSign (twoRowDeletionKernel (ι := J) k).toRepresentation := by
  intro a b c hab hac hbc v hv hw; apply Subtype.ext
  exact unsignedSubsetRepresentation_excludesTripleSign (k + 1) hab hac hbc
    (congrArg Subtype.val hv) (congrArg Subtype.val hw)

end TripleSign

section DistinctDegrees
open Equiv Set

variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "S" => Perm J
local notation "r" => ((n + 1) / 2)

private theorem degree_le_of_disjoint_negative_eigenvalues {k l : ℕ}
    (p : Fin k × Bool ↪ J) (v : typeATwoRowFDRep n l) (hv : v ≠ 0)
    (hs : ∀ i : Fin k, (typeATwoRowFDRep n l).ρ
      (swap (p (i, false)) (p (i, true))) v = -v) : k ≤ l := by
  classical
  cases l with
  | zero =>
    by_contra! h
    have e := hs ⟨0, h⟩
    exact hv (CharZero.eq_neg_self_iff.mp e)
  | succ l =>
    have hfv : v.val ≠ 0 := fun h ↦ hv (Subtype.ext h)
    obtain ⟨T, hT⟩ := Function.ne_iff.mp hfv
    have hmove (i : Fin k) :
        powersetCard.map (l + 1) (swap (p (i, false)) (p (i, true))).toEmbedding T ≠ T := by
      intro hf
      have he := congrFun (congrArg Subtype.val (hs i)) T
      change v.val (powersetCard.map (l + 1)
        (swap (p (i, false)) (p (i, true))).symm.toEmbedding T) = -(v.val T) at he
      rw [symm_swap, hf] at he; exact hT (CharZero.eq_neg_self_iff.mp he)
    have he := card_filter_swap_moves_subset_le p T
    simpa only [Finset.filter_true_of_mem (fun i _ ↦ hmove i), Finset.card_univ, Fintype.card_fin]
      using he

set_option backward.isDefEq.respectTransparency false in
/-- The two-row Specht representations in the permitted range have
distinct isomorphism classes. -/
theorem typeATwoRowFDRep_degree_eq_of_equiv (p : Fin r × Bool ↪ J)
    {k l : ℕ} (hk : k ≤ r) (hl : l ≤ r)
    (e : Representation.Equiv (typeATwoRowFDRep n k).ρ (typeATwoRowFDRep n l).ρ) : k = l := by
  have hle {a b : ℕ} (ha : a ≤ r)
      (f : Representation.Equiv (typeATwoRowFDRep n a).ρ (typeATwoRowFDRep n b).ρ) :
      a ≤ b := by
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      obtain ⟨v, hv, hs⟩ := exists_twoRowDeletionKernel_pair_eigenvector p ha
      let q := ((Fin.castLEEmb ha).prodMap (Function.Embedding.refl Bool)).trans p
      have hfv : f v ≠ 0 := f.toLinearEquiv.map_ne_zero_iff.mpr hv
      apply degree_le_of_disjoint_negative_eigenvalues q (f v) hfv; intro i
      let g := swap (q (i, false)) (q (i, true))
      have he := hs (Fin.castLE ha i)
      dsimp only [Fin.castLE] at he
      simp only [if_pos i.isLt, neg_one_smul] at he
      simpa only [g, Representation.Equiv.coe_toIntertwiningMap,
        map_smul, neg_one_smul, map_neg] using
        ((f.toIntertwiningMap.isIntertwining _ _ g v).symm.trans (congrArg f he))
  exact le_antisymm (hle hk e) (hle hl e.symm)

end DistinctDegrees

end Langlands.RealCoveringGroups

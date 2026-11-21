import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalSignedWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylComparison
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import TauCeti.Data.Fin.Basic

/-! # Petite type C Weyl representations in the given Cartan coordinates -/

noncomputable section

open Module RootPairing Langlands.RootData

namespace Langlands.RealCoveringGroups

variable {ι M N V : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
  [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N] [AddCommGroup V] [Module ℂ V]
  {P : RootPairing ι ℝ M N} [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {ρ : Representation ℂ P.weylGroup V} [Representation.IsIrreducible ρ]

set_option backward.isDefEq.respectTransparency false in
/-- The classification of petite type C Weyl representations holds under
the signed permutation identification from the specified coordinate basis.

Blueprint: unitary_shimura.petite_classical_classification
-/
theorem petiteWeylRepresentation_typeC_in_coordinates {n : ℕ}
    (e : Basis (Fin (n + 1)) ℝ M) (hroots : Set.range P.root = rootSetC e)
    (s : b.support ≃ Fin (n + 1))
    (hc : ∀ i j, b.cartanMatrix i j = CartanMatrix.C (n + 1) (s i) (s j))
    (hs : ∀ i : b.support, P.root i =
      if ((s i : Fin (n + 1)) : ℕ) + 1 < n + 1 then e (s i) - e (Order.succ (s i))
        else e (s i) + e (s i))
    (hρ : IsPetiteWeylRepresentation P b ρ) :
    let J := Fin (n + 1)
    let q := signedPermutationWeylEquiv_of_rootSetC P e hroots
    let R := ρ.comp q.toMonoidHom
    Nonempty (Representation.Equiv R (Representation.trivial ℂ (SignedPermutation J) ℂ)) ∨
      (∃ j, 2 * (j + 1) ≤ n + 1 ∧ Nonempty (Representation.Equiv R
        ((twoRowDeletionKernel (ι := J) j).toRepresentation.comp SemidirectProduct.rightHom))) ∨
      ∃ k, k ≤ n + 1 ∧ Nonempty (Representation.Equiv R (signedSubsetRepresentation (ι := J) k)) := by
  let q := signedPermutationWeylEquiv_of_rootSetC P e hroots
  have hstep (i j : Fin (n + 1)) (h : (i : ℕ) + 1 = (j : ℕ)) :
      AreAdjacentRoots P (s.symm i : ι) (s.symm j : ι) ∧
      q (SemidirectProduct.inr (Equiv.swap i j)) = weylGroup.ofIdx P (s.symm i : ι) := by
    have hi : (i : ℕ) + 1 < n + 1 := h ▸ j.isLt
    have hne : i ≠ j := by
      intro h'
      have := congrArg Fin.val h'
      omega
    have hne' : s.symm i ≠ s.symm j := s.symm.injective.ne hne
    have hsuc : Order.succ i = j := Fin.ext ((Fin.val_orderSucc_of_lt hi).trans h)
    have hr : P.root (s.symm i : ι) = e i - e j := by
      simpa only [s.apply_symm_apply, if_pos hi, hsuc] using hs (s.symm i)
    refine ⟨⟨b.linearIndependent_pair_of_ne hne', fun hz ↦ ?_⟩,
      signedPermutationWeylEquiv_of_rootSetC_swap P e hroots _ i j hne hr⟩
    have he := b.cartanMatrix_apply_eq_zero_iff_pairing.mpr hz
    rw [hc, s.apply_symm_apply, s.apply_symm_apply, CartanMatrix.C, Matrix.of_apply,
      if_neg hne, if_pos h] at he
    norm_num at he
  have hlast (i : Fin (n + 1)) (hi : (i : ℕ) + 1 = n + 1) :
      q (SemidirectProduct.inl (Pi.mulSingle i (-1 : ℤˣ))) = weylGroup.ofIdx P (s.symm i : ι) := by
    apply signedPermutationWeylEquiv_of_rootSetC_flip P e hroots
    have hn : ¬ (i : ℕ) + 1 < n + 1 := by omega
    simpa only [s.apply_symm_apply, if_neg hn, two_smul] using hs (s.symm i)
  simpa only [Fintype.card_fin] using
    (petiteWeylRepresentation_signed_trivial_or_twoRow_or_subset hρ q
      (fun h₃ ↦ by
        rw [Fintype.card_fin] at h₃
        let i : Fin (n + 1) := ⟨0, by omega⟩
        let j : Fin (n + 1) := ⟨1, by omega⟩
        let k : Fin (n + 1) := ⟨2, by omega⟩
        have hji : j ≠ i := by simp [Fin.ext_iff, i, j]
        have hjk : j ≠ k := by simp [Fin.ext_iff, j, k]
        have hik : i ≠ k := by simp [Fin.ext_iff, i, k]
        obtain ⟨ha, hswap₁⟩ := hstep i j rfl
        obtain ⟨_, hswap₂⟩ := hstep j k rfl
        exact ⟨j, i, k, s.symm i, s.symm j, hji, hjk, hik, (s.symm i).property,
          (s.symm j).property, ha, by simpa only [Equiv.swap_comm j i] using hswap₁, hswap₂⟩)
      (fun h₂ ↦ by
        rw [Fintype.card_fin] at h₂
        let i : Fin (n + 1) := ⟨n - 1, by omega⟩
        let j : Fin (n + 1) := Fin.last n
        have hj : (i : ℕ) + 1 = (j : ℕ) := by dsimp [i, j]; omega
        have hij : i ≠ j := by
          intro h
          have := congrArg Fin.val h
          omega
        obtain ⟨ha, hswap⟩ := hstep i j hj
        exact ⟨i, j, s.symm i, s.symm j, hij, (s.symm i).property, (s.symm j).property,
          ha, hswap, hlast j rfl⟩))

end Langlands.RealCoveringGroups

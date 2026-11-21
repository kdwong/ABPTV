import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedPermutationGenerators

/-! # Sign exclusion for the type D fork on signed subsets -/

noncomputable section

open Equiv

namespace Langlands.RealCoveringGroups

variable {I : Type*} [DecidableEq I]

local notation "D" => SemidirectProduct.inl (φ := coordinateSignAction I)
local notation "U" => SemidirectProduct.inr (φ := coordinateSignAction I)
local notation "flip[" c "]" => Pi.mulSingle c (-1 : ℤˣ)

/-- An adjacent unsigned transposition and the signed fork transposition
have no common negative eigenvector in the signed subset representation.

Blueprint: unitary_shimura.signed_subset_representations
-/
theorem signedSubsetRepresentation_eq_zero_of_swap_twisted_swap (k : ℕ)
    (a b c : I) (hbc : b ≠ c) (hac : a ≠ c) (v : Set.powersetCard I k → ℂ)
    (hs : signedSubsetRepresentation k (U (swap a b)) v = -v)
    (ht : signedSubsetRepresentation k (D (flip[b] * flip[c]) * U (swap b c)) v = -v) :
    v = 0 := by
  let d : SignedPermutation I := D flip[c]
  let ρ := signedSubsetRepresentation (ι := I) k
  have move (g : Perm I) : U g * d = D flip[g c] * U g := by
    dsimp only [d]
    rw [← coordinateSignAction_mulSingle, SemidirectProduct.inl_aut, mul_assoc,
      ← map_mul, inv_mul_cancel, map_one, mul_one]
  have hs' : U (swap a b) * d = d * U (swap a b) := by
    rw [move, swap_apply_of_ne_of_ne hac.symm hbc.symm]
  have hdd : flip[c] * flip[c] = (1 : I → ℤˣ) := by
    funext j
    by_cases h : c = j <;> simp [h]
  have ht' : U (swap b c) * d = d * (D (flip[b] * flip[c]) * U (swap b c)) := by
    rw [move, swap_apply_right]
    dsimp only [d]
    have hprod : (flip[c] : I → ℤˣ) * (flip[b] * flip[c]) = flip[b] := by
      calc
        _ = (flip[b] : I → ℤˣ) * (flip[c] * flip[c]) := mul_left_comm _ _ _
        _ = _ := by rw [hdd, mul_one]
    rw [← mul_assoc, ← map_mul, hprod]
  have transport {g u : SignedPermutation I} (h : u * d = d * g)
      (hv : ρ g v = -v) : ρ u (ρ d v) = -(ρ d v) := by
    rw [← Module.End.mul_apply, ← map_mul, h, map_mul, Module.End.mul_apply, hv, map_neg]
  have hswap (x y : I) :
      @swap I (fun u w ↦ Classical.propDecidable (u = w)) x y = swap x y :=
    congrArg (fun ce : DecidableEq I ↦ @swap I ce x y) (Subsingleton.elim _ _)
  have hz : ρ d v = 0 := by
    apply signedSubsetRepresentation_eq_zero_of_adjacent_swaps k a b c hbc hac
    · rw [hswap]
      exact transport hs' hs
    · rw [hswap]
      exact transport ht' ht
  exact (ρ.apply_bijective d).1 (hz.trans (map_zero (ρ d)).symm)

end Langlands.RealCoveringGroups

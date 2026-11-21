import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedSubsetRepresentations
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Perm.Sign

/-!
# Simple generators of the signed permutation group

Home node: `unitary_shimura.signed_subset_representations`.

The adjacent coordinate transpositions and the sign change on the last
coordinate generate the signed permutation group. The transpositions
generate the permutation subgroup, which conjugates the chosen sign change
to each of the other individual sign changes.
-/

noncomputable section

open scoped Classical BigOperators

namespace Langlands.RealCoveringGroups

/-- A permutation sends a sign function supported on one coordinate to the
corresponding sign function on the permuted coordinate. -/
theorem coordinateSignAction_mulSingle {ι : Type*} [DecidableEq ι] (p : Equiv.Perm ι)
    (i : ι) (u : ℤˣ) :
    coordinateSignAction ι p (Pi.mulSingle i u) = Pi.mulSingle (p i) u := by
  funext j
  change (Pi.mulSingle i u : ι → ℤˣ) (p.symm j) = (Pi.mulSingle (p i) u : ι → ℤˣ) j
  by_cases h : j = p i
  · subst j
    simp
  have h' : p.symm j ≠ i := fun he ↦ h ((p.apply_symm_apply j).symm.trans (congrArg p he))
  simp [Pi.mulSingle_eq_of_ne h', Pi.mulSingle_eq_of_ne h]

/-- The adjacent transpositions and the last-coordinate sign change
generate all signed permutations.

Blueprint: unitary_shimura.signed_subset_representations
-/
theorem signedPermutation_subgroup_eq_top_of_simple_generators (n : ℕ)
    (H : Subgroup (SignedPermutation (Fin (n + 1))))
    (hs : ∀ i : Fin n, SemidirectProduct.inr (Equiv.swap i.castSucc i.succ) ∈ H)
    (hf : SemidirectProduct.inl (Pi.mulSingle (Fin.last n) (-1 : ℤˣ)) ∈ H) :
    H = ⊤ := by
  let r : Equiv.Perm (Fin (n + 1)) →* SignedPermutation (Fin (n + 1)) :=
    SemidirectProduct.inr
  let l : (Fin (n + 1) → ℤˣ) →* SignedPermutation (Fin (n + 1)) :=
    SemidirectProduct.inl
  have hr : ∀ p, r p ∈ H := by
    intro p
    let K := H.toSubmonoid.comap r
    have hK : (⊤ : Submonoid (Equiv.Perm (Fin (n + 1)))) ≤ K := by
      rw [← Equiv.Perm.mclosure_swap_castSucc_succ n, Submonoid.closure_le]
      rintro _ ⟨i, rfl⟩
      exact hs i
    exact hK (Submonoid.mem_top p)
  have hflip (i : Fin (n + 1)) : l (Pi.mulSingle i (-1 : ℤˣ)) ∈ H := by
    let p := Equiv.swap (Fin.last n) i
    have he : l (Pi.mulSingle i (-1 : ℤˣ)) =
        r p * l (Pi.mulSingle (Fin.last n) (-1 : ℤˣ)) * (r p)⁻¹ := by
      change l (Pi.mulSingle i (-1 : ℤˣ)) =
        r p * l (Pi.mulSingle (Fin.last n) (-1 : ℤˣ)) * r p⁻¹
      rw [← SemidirectProduct.inl_aut, coordinateSignAction_mulSingle]
      simp [p, l]
    rw [he]
    exact H.mul_mem (H.mul_mem (hr p) hf) (H.inv_mem (hr p))
  have hl (ε : Fin (n + 1) → ℤˣ) : l ε ∈ H := by
    change ε ∈ H.comap l
    rw [← Finset.univ_prod_mulSingle ε]
    apply (H.comap l).prod_mem
    intro i _
    change l (Pi.mulSingle i (ε i)) ∈ H
    rcases Int.units_eq_one_or (ε i) with he | he
    · rw [he, Pi.mulSingle_one, map_one]
      exact H.one_mem
    · exact he ▸ hflip i
  apply top_unique
  intro g _
  rw [← SemidirectProduct.inl_left_mul_inr_right g]
  exact H.mul_mem (hl g.left) (hr g.right)

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedSubsetRepresentations
import Mathlib.RepresentationTheory.FiniteIndex

/-!
# The induced character realization of signed subset representations

For finite groups induction can be realized on left-equivariant functions
with action by right translation. The stabilizer of a subset of size \(k\)
is the product of the signed permutation groups on the subset and its
complement. Its character is the product of the signs on the subset.
-/

noncomputable section

open Equiv Set

namespace Langlands.RealCoveringGroups

variable {I : Type*} [Fintype I] [DecidableEq I]

private def subsetAction (k : ℕ) : SignedPermutation I →* Perm (powersetCard I k) where
  toFun g := subsetPermutation k g.right
  map_one' := by
    apply Equiv.ext
    intro A
    apply Subtype.ext
    exact Finset.map_refl
  map_mul' p q := by
    apply Equiv.ext
    intro A
    apply Subtype.ext
    exact (Finset.map_map q.right.toEmbedding p.right.toEmbedding A.1).symm

/-- The stabilizer of a subset in the group of signed permutations. -/
def signedSubsetStabilizer (k : ℕ) (A : powersetCard I k) : Subgroup (SignedPermutation I) where
  carrier := {g | subsetAction k g A = A}
  one_mem' := by simp
  mul_mem' := fun {g h} hg hh ↦ by
    change subsetAction k (g * h) A = A
    rw [map_mul, Perm.mul_apply, show subsetAction k h A = A from hh]
    exact hg
  inv_mem' := fun {g} hg ↦ by
    change subsetAction k g⁻¹ A = A
    rw [map_inv]
    exact ((Equiv.symm_apply_eq _).mpr hg.symm)

/-- The character of the subset stabilizer given by the product of the
coordinate signs on the subset. -/
def signedSubsetStabilizerCharacter (k : ℕ) (A : powersetCard I k) :
    signedSubsetStabilizer k A →* ℂ where
  toFun g := subsetSign g.val.left A.1
  map_one' := subsetSign_one A.1
  map_mul' g h := by
    change subsetSign (g.val.left * coordinateSignAction I g.val.right h.val.left) A.1 = _
    rw [subsetSign_mul, subsetSign_permute]
    have he := (signedSubsetStabilizer k A).inv_mem g.2
    change subsetAction k (g : SignedPermutation I)⁻¹ A = A at he
    have hm : A.1.map g.val.right.symm.toEmbedding = A.1 := congrArg Subtype.val he
    rw [hm]

/-- The character representation used to induce the signed subset representation. -/
def signedSubsetStabilizerRepresentation (k : ℕ) (A : powersetCard I k) :
    Representation ℂ (signedSubsetStabilizer k A) ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp (signedSubsetStabilizerCharacter k A)

omit [Fintype I] [DecidableEq I] in
/-- The signed subset representation is the finite-group induced function
representation for its subset stabilizer and the sign character on the
chosen subset.

Blueprint: unitary_shimura.signed_subset_representations
-/
theorem signedSubsetRepresentation_equiv_inducedFunctions (k : ℕ) (A : powersetCard I k) :
    Nonempty (Representation.Equiv (signedSubsetRepresentation (ι := I) k)
      (Representation.coind (signedSubsetStabilizer k A).subtype
        (signedSubsetStabilizerRepresentation k A))) := by
  classical
  let H := signedSubsetStabilizer k A
  let τ := signedSubsetStabilizerRepresentation k A
  let ρ := signedSubsetRepresentation (ι := I) k
  let B := Representation.coind H.subtype τ
  let F : ρ.IntertwiningMap B :=
    { toLinearMap :=
        { toFun := fun v ↦ ⟨fun g ↦ ρ g v A, fun s g ↦ by
            change ρ ((s : SignedPermutation I) * g) v A = τ s (ρ g v A)
            rw [map_mul, Module.End.mul_apply]
            change subsetSign s.val.left A.1 * (ρ g v) ((subsetPermutation k s.val.right).symm A)
              = subsetSign s.val.left A.1 * (ρ g v A)
            have hs : subsetPermutation k s.val.right A = A := s.2
            rw [(Equiv.symm_apply_eq _).mpr hs.symm]⟩
          map_add' := fun x y ↦ Subtype.ext (funext fun g ↦ congrFun (map_add (ρ g) x y) A)
          map_smul' := fun a x ↦ Subtype.ext (funext fun g ↦ congrFun (map_smul (ρ g) a x) A) }
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦
        Subtype.ext (funext fun h ↦ by
          change ρ h (ρ g x) A = ρ (h * g) x A
          rw [map_mul, Module.End.mul_apply]) }
  have htrans (T : powersetCard I k) :
      ∃ g : SignedPermutation I, subsetAction k g⁻¹ A = T ∧ g.left = 1 := by
    obtain ⟨p, hp⟩ := Perm.exists_map_finset_eq A.1 T.1 (A.2.trans T.2.symm)
    refine ⟨SemidirectProduct.inr p⁻¹, ?_, rfl⟩
    rw [← map_inv, inv_inv]
    exact Subtype.ext hp
  refine ⟨F.ofBijective ⟨?_, ?_⟩⟩
  · intro x y h
    funext T
    obtain ⟨g, hg, hg₁⟩ := htrans T
    have he := congrFun (congrArg Subtype.val h) g
    change subsetSign g.left A.1 * x (subsetAction k g⁻¹ A) =
      subsetSign g.left A.1 * y (subsetAction k g⁻¹ A) at he
    simpa only [hg, hg₁, subsetSign_one, one_mul] using he
  · intro f
    choose g hg using htrans
    let v : powersetCard I k → ℂ := fun T ↦ f.1 (g T)
    refine ⟨v, Subtype.ext (funext fun p ↦ ?_)⟩
    let T := subsetAction k p⁻¹ A
    let s := p * (g T)⁻¹
    have hs : s ∈ H := by
      change subsetAction k (p * (g T)⁻¹) A = A
      rw [map_mul, Perm.mul_apply, (hg T).1, show T = subsetAction k p⁻¹ A from rfl,
        ← Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Perm.one_apply]
    have hf := f.2 ⟨s, hs⟩ (g T)
    change f.1 (p * (g T)⁻¹ * g T) = subsetSign s.left A.1 * f.1 (g T) at hf
    rw [inv_mul_cancel_right] at hf
    have hleft : s.left = p.left := by
      change (p * (g T)⁻¹).left = p.left
      rw [SemidirectProduct.mul_left, SemidirectProduct.inv_left, (hg T).2, inv_one,
        map_one, map_one, mul_one]
    rw [hleft] at hf
    change subsetSign p.left A.1 * f.1 (g T) = f.1 p
    exact hf.symm

omit [Fintype I] [DecidableEq I] in
/-- The signed subset representation is the induction of the sign character
on the chosen subset, with the trivial character on its complement.

Blueprint: unitary_shimura.signed_subset_representations
-/
theorem signedSubsetRepresentation_equiv_ind [Finite I] (k : ℕ) (A : powersetCard I k) :
    Nonempty (Representation.Equiv (signedSubsetRepresentation (ι := I) k)
      (Representation.ind (signedSubsetStabilizer k A).subtype
        (signedSubsetStabilizerRepresentation k A))) := by
  classical
  let : Finite ℤˣ := Finite.of_surjective (fun b : Bool ↦ if b then -1 else 1) (fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩)
  let e : SignedPermutation I ≃ (I → ℤˣ) × Perm I := SemidirectProduct.equivProd
  let : Finite (SignedPermutation I) := Finite.of_injective e e.injective
  obtain ⟨f⟩ := signedSubsetRepresentation_equiv_inducedFunctions k A
  exact ⟨f.trans (Representation.equivOfIso
    (Rep.indCoindIso (Rep.of (signedSubsetStabilizerRepresentation k A)))).symm⟩

end Langlands.RealCoveringGroups

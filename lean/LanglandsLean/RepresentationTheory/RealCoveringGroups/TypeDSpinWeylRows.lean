import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteEvenSigned
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EvenSignedSubsetDuality
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoRowRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType

/-! # The Weyl representations occurring in the covering type D table -/

noncomputable section

open CategoryTheory Representation
open scoped Classical

namespace Langlands.RealCoveringGroups

/-- The type D Weyl rows use the smaller of two complementary subset
degrees. In middle degree the label records the sign after multiplication
of the complement operator by $(-1)^k$. -/
inductive TypeDSpinWeylRows (n : ℕ)
  | twoRow (k : Fin ((n + 1) / 2 + 1))
  | exterior (k : ℕ) (hk : 2 * k < n + 1)
  | middle (h : Even (n + 1)) (negative : Bool)

variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "r" => ((n + 1) / 2)
local notation "W" => evenSignedPermutation (ι := J)

private theorem typeDSpin_middleDegree (h : Even (n + 1)) : 2 * r = Fintype.card J := by
  obtain ⟨m, hm⟩ := h
  rw [Fintype.card_fin]
  omega

/-- The actual Weyl representation of a row of the covering type D table. -/
def typeDSpinWeylFDRep : TypeDSpinWeylRows n → FDRep ℂ W
  | .twoRow k => FDRep.of ((typeATwoRowFDRep n k.val).ρ.comp
      (SemidirectProduct.rightHom.comp (W).subtype))
  | .exterior k _ => FDRep.of ((signedSubsetRepresentation k).comp (W).subtype)
  | .middle h neg => FDRep.of ((evenSignedSubsetEigenspace r (typeDSpin_middleDegree h)
      ((-1 : ℂ) ^ r * if neg then -1 else 1)).toRepresentation)

/-- Complementation identifies the two complementary exterior degrees
after restriction to the even signed group. -/
def evenSignedSubsetComplementEquiv (k l : ℕ) (h : k + l = Fintype.card J) :
    Representation.Equiv ((signedSubsetRepresentation k).comp (W).subtype)
      ((signedSubsetRepresentation l).comp (W).subtype) := by
  let E := subsetComplementLinearEquiv k l h
  refine Representation.Equiv.mk E fun g ↦ ?_
  apply LinearMap.ext
  intro f
  change E (signedSubsetRepresentation k g.val f) = signedSubsetRepresentation l g.val (E f)
  rw [subsetComplementLinearEquiv_sign_equivariant,
    show totalCoordinateSign g.val = 1 from g.property, one_smul]

set_option backward.isDefEq.respectTransparency false in
/-- In rank at least three, exclusion of the triple sign limits an
irreducible even signed representation to the Weyl rows of Table 5. -/
theorem exists_typeDSpinWeylRow (hn : 2 ≤ n)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ W V)
    [IsIrreducible ρ] (h : ExcludesTripleSign (ρ.comp (evenSignedUnsigned (I := J)))) :
    ∃ a : TypeDSpinWeylRows n, Nonempty (Representation.Equiv ρ (typeDSpinWeylFDRep a).ρ) := by
  classical
  let i : Fin 3 ↪ J := Fin.castLEEmb (by omega)
  rcases evenSignedPermutation_trivial_or_twoRow_or_subset_of_card ρ i h with
    h₁ | ⟨l, hl, h₂⟩ | ⟨k, hk, h₃⟩
  · exact ⟨.twoRow ⟨0, by omega⟩, h₁⟩
  · rw [Fintype.card_fin] at hl
    exact ⟨.twoRow ⟨l + 1, by omega⟩, h₂⟩
  · rcases h₃ with ⟨hneq, ⟨e⟩⟩ | ⟨hmid, c, hc, ⟨e⟩⟩
    · rw [Fintype.card_fin] at hk hneq
      by_cases hlt : 2 * k < n + 1
      · exact ⟨.exterior k hlt, ⟨e⟩⟩
      · let l := n + 1 - k
        have hl : 2 * l < n + 1 := by dsimp only [l]; omega
        have hs : k + l = Fintype.card J := by rw [Fintype.card_fin]; dsimp only [l]; omega
        exact ⟨.exterior l hl, ⟨e.trans (evenSignedSubsetComplementEquiv k l hs)⟩⟩
    · have hk' : k = r := by rw [Fintype.card_fin] at hmid; omega
      subst k
      have hEven : Even (n + 1) := by rw [Fintype.card_fin] at hmid; exact ⟨r, by omega⟩
      let neg := decide (c ≠ (-1 : ℂ) ^ r)
      have hc' : c = (-1 : ℂ) ^ r * if neg then -1 else 1 := by
        rcases Nat.even_or_odd r with hr | hr <;> rcases hc with he | he <;>
          simp [neg, he, hr.neg_one_pow] <;> norm_num
      refine ⟨.middle hEven neg, ?_⟩
      change Nonempty (Representation.Equiv ρ
        (evenSignedSubsetEigenspace r hmid ((-1 : ℂ) ^ r * if neg then -1 else 1)).toRepresentation)
      rw [← hc']
      exact ⟨e⟩

/-- The Weyl representation in each row is self-contragredient, including
each separate middle degree sign. -/
def typeDSpinWeylFDRep_selfDual (a : TypeDSpinWeylRows n) :
    Representation.Equiv (typeDSpinWeylFDRep a).ρ
      (Representation.dual (typeDSpinWeylFDRep a).ρ) := by
  cases a with
  | twoRow k =>
    let φ := SemidirectProduct.rightHom.comp (W).subtype
    let τ := (typeATwoRowFDRep n k.val).ρ
    let e := typeATwoRowFDRep_selfDual n k.val
    refine Representation.Equiv.mk e.toLinearEquiv (fun g ↦ ?_)
    change e.toLinearEquiv.toLinearMap.comp (τ (φ g)) =
      (Module.Dual.transpose (τ (φ g⁻¹))).comp e.toLinearEquiv.toLinearMap
    rw [map_inv φ]
    exact e.isIntertwining' (φ g)
  | exterior k hk =>
    let e := signedSubsetRepresentationSelfDual (ι := J) k
    exact Representation.Equiv.mk e.toLinearEquiv (fun g ↦ e.isIntertwining' g.val)
  | middle h neg =>
    let t := (-1 : ℂ) ^ r * if neg then -1 else 1
    have ht : t * t = 1 := by
      cases neg <;> simp [t, ← mul_pow] <;> ring
    exact evenSignedSubsetEigenspaceSelfDual r (typeDSpin_middleDegree h) t ht (MonoidHom.id W)

/-- Each Weyl representation specified by the table is irreducible. -/
theorem typeDSpinWeylFDRep_irreducible (a : TypeDSpinWeylRows n) : IsIrreducible (typeDSpinWeylFDRep a).ρ := by
  cases a with
  | twoRow k =>
    let p := SemidirectProduct.rightHom.comp (W).subtype
    have hp : Function.Surjective p := fun g ↦ ⟨evenSignedUnsigned g, rfl⟩
    change IsIrreducible ((typeATwoRowFDRep n k.val).ρ.comp p)
    apply (irreducible_comp_surjective_iff p hp (typeATwoRowFDRep n k.val).ρ).mpr
    obtain ⟨k, hk⟩ := k
    cases k with
    | zero => exact trivialComplexRepresentation_irreducible
    | succ k => exact twoRowDeletionKernel_irreducible (by rw [Fintype.card_fin]; omega)
  | exterior k hk =>
    exact signedSubsetRepresentation_even_irreducible k (by rw [Fintype.card_fin]; omega)
      (by rw [Fintype.card_fin]; omega)
  | middle h neg =>
    let t := (-1 : ℂ) ^ r * if neg then -1 else 1
    have ht : t * t = 1 := by cases neg <;> simp [t, ← mul_pow] <;> ring
    exact evenSignedSubsetEigenspace_irreducible r (typeDSpin_middleDegree h) t ht

end Langlands.RealCoveringGroups

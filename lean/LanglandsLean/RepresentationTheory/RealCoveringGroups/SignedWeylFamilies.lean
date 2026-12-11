import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoRowRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedSubsetRepresentations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.QuotientRepresentationIrreducibility

noncomputable section
open Representation
open scoped MonoidAlgebra

namespace Langlands.RealCoveringGroups
variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "S" => SignedPermutation J

/-- The signed subset representation of degree zero on a finite coordinate set is trivial. -/
-- Deliberately unmarked: this is the degree-zero signed subset representation
-- identified with the trivial representation.
def signedSubsetZeroEquivTrivial_of_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (signedSubsetRepresentation (ι := ι) 0).Equiv
      (Representation.trivial ℂ (SignedPermutation ι) ℂ) := by
  classical
  let T : Set.powersetCard ι 0 := ⟨∅, Finset.card_empty⟩
  have hT (U : Set.powersetCard ι 0) : U = T := Subtype.ext (Finset.card_eq_zero.mp U.2)
  letI : Unique (Set.powersetCard ι 0) := { default := T, uniq := hT }
  refine Representation.Equiv.mk (LinearEquiv.funUnique (Set.powersetCard ι 0) ℂ ℂ)
    (fun g ↦ LinearMap.ext fun f ↦ ?_)
  change signedSubsetRepresentation 0 g f T = f T
  rw [signedSubsetRepresentation_apply, hT ((subsetPermutation 0 g.right).symm T)]
  simp [T, subsetSign]

/-- The signed subset representation of degree zero is trivial. -/
def signedSubsetZeroEquivTrivial :
    (signedSubsetRepresentation (ι := J) 0).Equiv (Representation.trivial ℂ S ℂ) := by
  exact signedSubsetZeroEquivTrivial_of_fintype

/-- The Weyl representation obtained from the two-row Specht
representation of the permutation quotient. -/
abbrev signedTwoRow (n k : ℕ) :=
  (typeATwoRowFDRep n k).ρ.comp (SemidirectProduct.rightHom : SignedPermutation (Fin (n + 1)) →* _)

theorem signedTwoRow_irreducible (k : ℕ) (hk : 2 * k ≤ n + 1) :
    Representation.IsIrreducible (signedTwoRow n k) := by
  apply (irreducible_comp_surjective_iff _ (fun g ↦ ⟨SemidirectProduct.inr g, rfl⟩) _).mpr
  cases k with
  | zero => exact trivialComplexRepresentation_irreducible
  | succ k => exact twoRowDeletionKernel_irreducible (by simpa using hk)

/-- A finite-dimensional irreducible representation embeds in another
irreducible representation precisely when the two are isomorphic. -/
theorem irreducible_embedding_iff_equiv
    {H U V : Type*} [Group H] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V]
    {r : Representation ℂ H U} {s : Representation ℂ H V}
    [Representation.IsIrreducible r] [Representation.IsIrreducible s] :
    (∃ f : IntertwiningMap r s, Function.Injective f) ↔ Nonempty (r.Equiv s) := by
  constructor
  · rintro ⟨f, hf⟩
    letI : Nontrivial r.asModule := IsSimpleModule.nontrivial ℂ[H] r.asModule
    letI : Nontrivial U := r.asModuleEquiv.symm.toEquiv.nontrivial
    have h : f ≠ 0 := by
      intro hz
      obtain ⟨v, hv⟩ := exists_ne (0 : U)
      apply hv
      apply hf
      simp [hz]
    exact ⟨f.ofBijective ⟨hf, (Representation.IsIrreducible.surjective_or_eq_zero f).resolve_right h⟩⟩
  · rintro ⟨f⟩
    exact ⟨f.toIntertwiningMap, f.injective⟩

end Langlands.RealCoveringGroups

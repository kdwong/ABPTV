import LanglandsLean.RepresentationTheory.HarishChandra.Induction.DistinguishedInducedConstituent

/-!
# The chosen distinguished constituent (ABPTV Definition 5.5)

A representative is the ordinary quotient of two submodules from the existing
existence theorem. For the principal-series application, use the original joint
compact/Lie action algebra and the compact extension of the inducing type.
This conditional construction does not discharge original-geometric existence.
The subsequent Langlands and fixed-character comparisons are separate assertions.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {K U A V : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
  [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V] [Module A V]
  [IsScalarTower ℂ A V] {κ : K →* A} {τ : Representation ℂ K U}

namespace HasDistinguishedTypeSubquotient

/-- The numerator of the chosen ordinary subquotient.

Blueprint: unitary_shimura.distinguished_type_subquotient
-/
def numerator (h : HasDistinguishedTypeSubquotient (V := V) κ τ) : Submodule A V :=
  h.choose

/-- The denominator of the chosen ordinary subquotient.

Blueprint: unitary_shimura.distinguished_type_subquotient
-/
def denominator (h : HasDistinguishedTypeSubquotient (V := V) κ τ) :
    Submodule A h.numerator :=
  h.choose_spec.choose

/-- A representative of the distinguished constituent J in Definition 5.5.
It inherits the ordinary quotient module structure from the existence witness.

Blueprint: unitary_shimura.distinguished_type_subquotient
-/
abbrev constituent (h : HasDistinguishedTypeSubquotient (V := V) κ τ) :=
  h.numerator ⧸ h.denominator

/-- The chosen constituent is irreducible for the original action algebra.

Blueprint: unitary_shimura.distinguished_type_subquotient
-/
theorem constituent_isSimple (h : HasDistinguishedTypeSubquotient (V := V) κ τ) :
    IsSimpleModule A h.constituent :=
  h.choose_spec.choose_spec.1

/-- The prescribed compact type occurs with multiplicity one in J.

Blueprint: unitary_shimura.distinguished_type_subquotient
-/
theorem constituent_multiplicity (h : HasDistinguishedTypeSubquotient (V := V) κ τ) :
    Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ h.constituent)) = 1 :=
  h.choose_spec.choose_spec.2.1

/-- Every irreducible subquotient containing the specified compact type is
isomorphic to J for the original action algebra.

Blueprint: unitary_shimura.distinguished_type_subquotient
-/
theorem constituent_unique (h : HasDistinguishedTypeSubquotient (V := V) κ τ)
    (P : Submodule A V) (N : Submodule A P) (hs : IsSimpleModule A (P ⧸ N))
    (f : τ.IntertwiningMap (algebraActionRepresentation κ (P ⧸ N))) (hf : f ≠ 0) :
    Nonempty (h.constituent ≃ₗ[A] (P ⧸ N)) :=
  h.choose_spec.choose_spec.2.2 P N hs f hf

end HasDistinguishedTypeSubquotient

section JointActions

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {μ : Representation ℂ K U} {ρ : Representation ℂ K V}
  {d : g →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- The distinguished constituent with the original joint compact/Lie actions.
For the normalized principal series, existence is supplied by its distinguished
subquotient theorem. This is the same ordinary quotient, not a new carrier.

Blueprint: unitary_shimura.distinguished_type_subquotient
-/
abbrev distinguishedJointConstituent (h : HasDistinguishedJointTypeSubquotient μ ρ d) :=
  HasDistinguishedTypeSubquotient.constituent
    (κ := jointActionCompactHom ρ d) (τ := μ) h

end JointActions

end Langlands.RealCoveringGroups


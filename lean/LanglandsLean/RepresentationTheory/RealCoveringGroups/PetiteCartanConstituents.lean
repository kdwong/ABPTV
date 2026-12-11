import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicitySummands
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRestrictionClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerCorrespondence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootElementSpectral
import Mathlib.RepresentationTheory.FinGroupCharZero

/-! # Genuine constituents on the covering Cartan -/

noncomputable section

open Representation
open scoped MonoidAlgebra

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- A prescribed nonzero vector has nonzero projection to a finite-dimensional
irreducible summand of a semisimple finite-dimensional representation. -/
theorem exists_irreducible_fdRep_split_intertwiner
    {G : Type*} {V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [IsSemisimpleRepresentation ρ]
    (v : V) (hv : v ≠ 0) :
    ∃ (δ : FDRep ℂ G) (hδ : IsIrreducible δ.ρ)
      (i : IntertwiningMap δ.ρ ρ) (p : IntertwiningMap ρ δ.ρ),
      (∀ x, p (i x) = x) ∧ p v ≠ 0 := by
  obtain ⟨S, hS, i, p, hp, hpv⟩ := exists_irreducible_split_intertwiner_of_ne_zero ρ v hv
  letI : Module.Finite ℂ (RestrictScalars ℂ ℂ[G] S) :=
    Module.Finite.of_injective i.toLinearMap (show Function.LeftInverse p i from hp).injective
  exact ⟨FDRep.of (Representation.ofModule (k := ℂ) (G := G) S), hS, i, p, hp, hpv⟩

/-- Every nonzero finite-dimensional representation of a finite group
contains an irreducible finite-dimensional representation.

Blueprint: unitary_shimura.petite_rotation_differential
-/
theorem exists_irreducible_fdRep_intertwiner_of_finite
    {G : Type*} {V : Type} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ G V) :
    ∃ (δ : FDRep ℂ G) (f : IntertwiningMap δ.ρ ρ),
      Representation.IsIrreducible δ.ρ ∧ Function.Injective f := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨δ, hi, i, p, hp, _⟩ := exists_irreducible_fdRep_split_intertwiner ρ v hv
  exact ⟨δ, i, hi, (show Function.LeftInverse p i from hp).injective⟩

end Langlands.RealCoveringGroups


import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFinite
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Compact types as isomorphism classes

A compact type is an isomorphism class of smooth irreducible
finite-dimensional complex representations of the given compact Lie group.
The representatives are the existing `FDRep ℂ K` objects. Mathlib's existing
full subcategory retains the smooth irreducible objects, and its existing
isomorphism setoid defines the quotient. No representation carrier or
intertwiner is replaced.

## Conversion glossary

The real scalar action on an `FDRep ℂ K` object is restriction of its given
complex scalar action. The compatible scalar tower is the existing
`IsScalarTower.restrictScalars`. Smoothness is exactly the previously
defined `IsSmoothFiniteRepresentation` on the actual representation.

## Knowledge base

The home node is `unitary_shimura.notation`, in
`RepresentationTheory.RealCoveringGroups`.
-/

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]

local instance (τ : FDRep ℂ K) : Module ℝ τ := Module.restrictScalars ℝ ℂ τ
local instance (τ : FDRep ℂ K) : IsScalarTower ℝ ℂ τ :=
  IsScalarTower.restrictScalars ℝ ℂ τ

private def smoothIrreducibleCompactRepresentations : ObjectProperty (FDRep ℂ K) :=
  fun τ ↦ IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ τ) τ.ρ ∧
    Representation.IsIrreducible τ.ρ

/-- A compact type is an actual isomorphism class of smooth irreducible
finite-dimensional complex representations of the specified compact Lie group.

Blueprint: unitary_shimura.notation
-/
def CompactType [LieGroup I ∞ K] [CompactSpace K] :=
  Quotient (isIsomorphicSetoid
    (smoothIrreducibleCompactRepresentations (I := I) (K := K)).FullSubcategory)

variable [LieGroup I ∞ K] [CompactSpace K]

/-- The compact type represented by the given existing finite-dimensional
representation, with its smoothness and irreducibility proofs.

Blueprint: unitary_shimura.notation
-/
def compactTypeMk (τ : FDRep ℂ K)
    (hs : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ τ) τ.ρ)
    (hi : Representation.IsIrreducible τ.ρ) : CompactType (I := I) (K := K) :=
  Quotient.mk _ ⟨τ, hs, hi⟩

/-- Two smooth irreducible representatives define the same compact type
precisely when they are isomorphic in the existing representation category.

Blueprint: unitary_shimura.notation
-/
theorem compactTypeMk_eq_iff (τ υ : FDRep ℂ K)
    (hτs : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ τ) τ.ρ)
    (hτi : Representation.IsIrreducible τ.ρ)
    (hυs : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ υ) υ.ρ)
    (hυi : Representation.IsIrreducible υ.ρ) :
    compactTypeMk (I := I) τ hτs hτi = compactTypeMk (I := I) υ hυs hυi ↔
      Nonempty (τ ≅ υ) := by
  let P := smoothIrreducibleCompactRepresentations (I := I) (K := K)
  constructor
  · intro h
    obtain ⟨e⟩ := Quotient.exact h
    exact ⟨P.ι.mapIso e⟩
  · rintro ⟨e⟩
    exact Quotient.sound ⟨P.isoMk e⟩

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SemisimpleDistinguishedType
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteCompactIntertwinerLifting
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SmoothLocallyFiniteSubrepresentations

/-!
# The irreducible subquotient containing a compact type of multiplicity one

The algebra span of the type is finitely generated. The quotient by any
maximal proper submodule retains the type. Compact exactness then shows
that every proper submodule is contained in that maximal submodule.
-/

noncomputable section

open scoped Manifold ContDiff
namespace Langlands.RealCoveringGroups

variable {K U A V : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
  [Ring A] [Algebra ℂ A] (κ : K →* A)
  [AddCommGroup V] [Module ℂ V]
  [Module A V] [IsScalarTower ℂ A V] {τ : Representation ℂ K U}

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K]
  [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
  [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- A nonzero intertwiner from a finite-dimensional smooth compact representation
of multiplicity one generates an algebra submodule with a unique maximal
proper submodule. Its simple quotient retains multiplicity one. Every simple
subquotient of the ambient module containing the type is isomorphic to it.

Blueprint: unitary_shimura.distinguished_type_subquotient
-/
theorem exists_distinguished_type_subquotient
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hV : IsSmoothLocallyFinite (I := I) (algebraActionRepresentation κ V))
    (f : τ.IntertwiningMap (algebraActionRepresentation κ V)) (hf : f ≠ 0)
    (hdim : Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ V)) = 1) :
    let P := Submodule.span A (Set.range f)
    ∃ N : Submodule A P,
      IsSimpleModule A (P ⧸ N) ∧
      Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ (P ⧸ N))) = 1 ∧
      (∀ S : Submodule A P, S ≠ ⊤ → S ≤ N) ∧
      (∀ (S : Submodule A V) (T : Submodule A S),
        IsSimpleModule A (S ⧸ T) →
        ∀ g : τ.IntertwiningMap (algebraActionRepresentation κ (S ⧸ T)), g ≠ 0 →
          Nonempty ((P ⧸ N) ≃ₗ[A] (S ⧸ T))) := by
  exact exists_distinguished_type_subquotient_of_semisimple κ
    (isSemisimpleRepresentation_of_smoothLocallyFinite _ hV) f hf hdim

omit [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U] [Module ℝ V] [IsScalarTower ℝ ℂ V] in
/-- Existence of a simple subquotient containing the specified compact type
with multiplicity one and unique among simple subquotients containing it.

Blueprint: unitary_shimura.distinguished_type_subquotient
-/
def HasDistinguishedTypeSubquotient (τ : Representation ℂ K U) : Prop :=
  ∃ (P : Submodule A V) (N : Submodule A P),
    IsSimpleModule A (P ⧸ N) ∧
    Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ (P ⧸ N))) = 1 ∧
    ∀ (S : Submodule A V) (T : Submodule A S), IsSimpleModule A (S ⧸ T) →
      ∀ a : τ.IntertwiningMap (algebraActionRepresentation κ (S ⧸ T)), a ≠ 0 →
        Nonempty ((P ⧸ N) ≃ₗ[A] (S ⧸ T))

/-- Multiplicity one in a smooth locally finite module gives the distinguished
simple subquotient.

Blueprint: unitary_shimura.distinguished_type_subquotient
-/
theorem hasDistinguishedTypeSubquotient_of_finrank_eq_one
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hV : IsSmoothLocallyFinite (I := I) (algebraActionRepresentation κ V))
    (hdim : Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ V)) = 1) :
    HasDistinguishedTypeSubquotient (V := V) κ τ := by
  have hpos : 0 < Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ V)) :=
    hdim.symm ▸ Nat.zero_lt_one
  let := Module.finite_of_finrank_pos hpos
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  obtain ⟨N, hN, hmult, _, huniq⟩ := exists_distinguished_type_subquotient κ hτ hV f hf hdim
  exact ⟨Submodule.span A (Set.range f), N, hN, hmult, huniq⟩

end Langlands.RealCoveringGroups

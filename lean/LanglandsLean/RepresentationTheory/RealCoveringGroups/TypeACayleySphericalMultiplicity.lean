import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyCompactExhaustion

/-! # Spherical irreducibility of a level-two orthogonal factor -/

noncomputable section

open Matrix Representation
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {J β X : Type*} [Fintype J] [DecidableEq J] [LinearOrder J]
  [Fintype β] [DecidableEq β]
  [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]

local notation "SO" => (Matrix.specialOrthogonalGroup J ℝ : Type _)
local notation "A" => specialLinearDiagonalCartan J
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₛ" => 𝓘(ℝ, ↥S)
local notation "N" => (K ⊓ Subgroup.normalizer (A : Set (Matrix.SpecialLinearGroup J ℝ)))
set_option quotPrecheck false in
local notation "M" => (A).subgroupOf N
local notation "rN" => (typeACompactNormalizerToOrthogonal (ι := J))
local notation "eK" => (specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J))
set_option quotPrecheck false in
local notation "sph[" ρ "]" =>
  normalizerMultiplicityRepresentation M (MonoidHom.comp ρ rN) (Representation.trivial ℂ ↥N ℂ)
set_option quotPrecheck false in
local notation "deleteType[" k "]" => (twoRowDeletionKernel (ι := J) k).toRepresentation.comp
  (typeACompactWeylEquiv (ι := J)).toMonoidHom

/-- An equivalence to a representation with trivial action gives trivial action.

Blueprint: unitary_shimura.type_a_spherical_petite_realization
-/
theorem representation_eq_one_of_equiv {H V W : Type*} [Monoid H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {r : Representation ℂ H V} {s : Representation ℂ H W}
    (e : Representation.Equiv r s) (hs : s = 1) : r = 1 := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  let f := e.toIntertwiningMap
  have hf : Function.Injective f := e.injective
  apply hf
  simpa only [MonoidHom.one_apply, Module.End.one_apply, hs] using
    f.isIntertwining r s g v

variable [Nonempty J]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- If a smooth irreducible special orthogonal representation has level at most
two on one coordinate plane, its nonzero type A spherical multiplicity is
irreducible and is either trivial or a two-row deletion representation.

Blueprint: unitary_shimura.type_a_spherical_petite_realization
-/
theorem typeAOrthogonalSphericalMultiplicity_classEquiv_of_reference_bound
    (f : Fin 2 ⊕ β ≃ J) (hX : Module.Finite ℂ X)
    (ρ : Representation ℂ SO X) [Representation.IsIrreducible ρ]
    (hs : IsSmoothFiniteRepresentation (I := Iₛ) hX ρ)
    [Nontrivial (NormalizerMultiplicity M (ρ.comp rN) (Representation.trivial ℂ ↥N ℂ))]
    (hl : ∀ z, (imaginaryFiniteRepresentationDifferential hX ρ hs
      (rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation f)
        (typeACompactPlaneRotation_zero f))).HasEigenvalue z → ‖z‖ ≤ 2) :
    Representation.IsIrreducible sph[ρ] ∧ (sph[ρ] = 1 ∨
      ∃ k, 2 * (k + 1) ≤ Fintype.card J ∧
        Nonempty (Representation.Equiv sph[ρ] deleteType[k])) := by
  let ρ' := ρ.comp (eK).symm.toMonoidHom
  let E := compactMultiplicityRepresentationEquivNormalizer (μ := ρ')
    (trivial_comp_cartan_inclusion A K)
  have hcompact := typeAOrthogonalCompact_exhaustion_of_reference_bound f hX ρ hs hl
  obtain ⟨hI, hclass⟩ := typeA_sphericalMultiplicity_of_compact_classification ρ' (by
    rcases hcompact with htriv | ⟨k, hk, q, c, hc, ⟨u⟩⟩
    · obtain ⟨u⟩ := htriv
      exact Or.inl ⟨Representation.Equiv.mk u.toLinearEquiv (fun g ↦ u.isIntertwining' ((eK).symm g))⟩
    · exact Or.inr ⟨k, hk, q, c, hc,
        ⟨Representation.Equiv.mk u.toLinearEquiv (fun g ↦ u.isIntertwining' ((eK).symm g))⟩⟩)
  let := hI
  refine ⟨irreducible_of_representationEquiv E, ?_⟩
  rcases hclass with htriv | ⟨k, hk, ⟨F⟩⟩
  · exact Or.inl (representation_eq_one_of_equiv E htriv)
  · exact Or.inr ⟨k, hk, ⟨E.trans F⟩⟩

end Langlands.RealCoveringGroups

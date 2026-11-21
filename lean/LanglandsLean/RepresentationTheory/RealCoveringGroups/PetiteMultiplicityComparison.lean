import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicityWeylAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerMultiplicityDuality
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerMultiplicityMap
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerTensorUnit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.IsotypicContainment
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactTypeLevel

/-! # Contravariant multiplicities of a normalizer tensor action -/

noncomputable section

open Representation
open scoped MonoidAlgebra TensorProduct ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {G : Type*} [Group G] {A K : Subgroup G} [Finite ↥(A ⊓ K)]

local notation "M" => A ⊓ K
local notation "N" => K ⊓ Subgroup.normalizer (A : Set G)
local notation "D" => A.subgroupOf N
local notation "iM" => Subgroup.inclusion (inf_le_right : M ≤ K)
local notation "iN" => Subgroup.inclusion (inf_le_left : N ≤ K)
local notation "Q" => ↥N ⧸ D

variable {F V U : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

/-- The evaluation map identifies a finite-dimensional representation with
its double contragredient.

Blueprint: unitary_shimura.compact_multiplicity_weyl_action
-/
theorem nonempty_representation_equiv_doubleDual {H : Type*} [Group H]
    (σ : Representation ℂ H V) : Nonempty (σ.Equiv σ.dual.dual) := by
  refine ⟨Representation.Equiv.mk (Module.evalEquiv ℂ V) ?_⟩
  intro g
  ext v l
  change l (σ g v) = (σ.dual g⁻¹ l) v
  rw [Representation.dual_apply, inv_inv]
  rfl

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ V] [FiniteDimensional ℂ U] in
/-- A simple constituent of an isotypic representation is isomorphic to
its isotypic type.

Blueprint: unitary_shimura.compact_multiplicity_weyl_action
-/
theorem nonempty_representation_equiv_of_isotypic_of_injective
    {H : Type*} [Group H] {δ : Representation ℂ H F}
    {π : Representation ℂ H V} {ρ : Representation ℂ H U}
    [Representation.IsIrreducible δ]
    (h : IsIsotypicOfType ℂ[H] ρ.asModule π.asModule)
    (f : IntertwiningMap δ ρ) (hf : Function.Injective f) :
    Nonempty (δ.Equiv π) := by
  let L := IntertwiningMap.equivLinearMapAsModule δ ρ f
  let R := LinearEquiv.ofInjective L hf
  let : IsSimpleModule ℂ[H] L.range := IsSimpleModule.congr R.symm
  obtain ⟨e⟩ := h L.range
  let E := R.trans e
  let g := (IntertwiningMap.equivLinearMapAsModule δ π).symm E.toLinearMap
  exact ⟨g.ofBijective E.bijective⟩

/-- For the normalizer tensor action on the restriction of a compact
representation, the multiplicity space of Definition 10.5 carries the
dual of the tensor factor.

Blueprint: unitary_shimura.compact_multiplicity_weyl_action
-/
theorem nonempty_compactMultiplicity_equiv_dual_of_tensor
    {δ : Representation ℂ ↥M F} [IsIrreducible δ]
    {μ₀ : Representation ℂ ↥K F} {μ : Representation ℂ ↥K U}
    (hδ : μ₀.comp iM = δ) (σ : Representation ℂ Q V)
    (e : (normalizerTensorRepresentation D (μ₀.comp iN) σ).Equiv (μ.comp iN)) :
    Nonempty ((compactMultiplicityRepresentation (μ := μ) hδ).Equiv σ.dual) := by
  let d := (normalizerCartanIntersectionEquiv A K).trans
    (MulEquiv.subgroupCongr (inf_comm K A))
  let : Finite D := Finite.of_equiv ↥M d.symm.toEquiv
  let τ₀ := μ₀.comp iN
  let τ := μ.comp iN
  have hres : τ₀.comp (D).subtype = δ.comp d.toMonoidHom := by rw [← hδ]; rfl
  let : IsIrreducible (τ₀.comp (D).subtype) := by
    rw [hres]
    exact (irreducible_comp_surjective_iff d.toMonoidHom d.surjective δ).mpr inferInstance
  let e₁ := (normalizerTensorUnitEquiv D τ₀ σ).trans (normalizerMultiplicityEquiv D τ₀ e)
  let e₂ := ((compactMultiplicityRepresentationEquivNormalizer (μ := μ) hδ).symm.trans
    (normalizerMultiplicityDualEquiv D τ₀ τ))
  have he₁ : Nonempty ((normalizerMultiplicityRepresentation D τ₀ τ).dual.Equiv σ.dual) := by
    refine ⟨Representation.Equiv.mk e₁.toLinearEquiv.dualMap ?_⟩
    intro g
    ext l v
    change l ((normalizerMultiplicityRepresentation D τ₀ τ) g⁻¹ (e₁ v)) =
      l (e₁ (σ g⁻¹ v))
    exact congrArg l (e₁.toIntertwiningMap.isIntertwining _ _ (g⁻¹) v).symm
  exact ⟨e₂.trans he₁.some⟩

end Langlands.RealCoveringGroups


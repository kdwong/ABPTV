import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentCharacterPetiteTypes

/-! # Irreducible scalar actions and their inducing characters -/

noncomputable section

open Representation
open scoped MonoidAlgebra

namespace Langlands.RealCoveringGroups

/-- Every representation on the one-dimensional complex vector space
is irreducible. -/
theorem isIrreducible_representation_on_complex
    {G : Type*} [Group G] (ρ : Representation ℂ G ℂ) :
    Representation.IsIrreducible ρ := by
  let : Nontrivial (Subrepresentation ρ) :=
    ⟨⊥, ⊤, fun h ↦ bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
  refine ⟨fun L ↦ ?_⟩
  by_cases h : L.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective h)
  · right
    apply Subrepresentation.toSubmodule_injective
    obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have h₁ : (1 : ℂ) ∈ L.toSubmodule := by
      simpa [smul_eq_mul, hne] using L.toSubmodule.smul_mem v⁻¹ hv
    apply top_unique
    intro z _
    simpa using L.toSubmodule.smul_mem z h₁

/-- If an irreducible representation acts by a scalar character on
every vector, it is isomorphic to that one-dimensional character. -/
theorem nonempty_equiv_scalar_character_of_irreducible
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]
    (χ : G →* ℂˣ) (hχ : ∀ g v, ρ g v = (χ g : ℂ) • v) :
    Nonempty (Representation.Equiv
      (scalarCharacterTwist χ (Representation.trivial ℂ G ℂ)) ρ) := by
  let : Nontrivial ρ.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  let : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let L : Subrepresentation ρ :=
    ⟨ℂ ∙ v, fun g {w} hw ↦ by
      rw [hχ]
      exact (ℂ ∙ v).smul_mem (χ g : ℂ) hw⟩
  have hvL : v ∈ L.toSubmodule := Submodule.mem_span_singleton_self v
  have hL : L = ⊤ := (eq_bot_or_eq_top L).resolve_left (fun hz ↦ by
    have hw := hvL
    rw [hz] at hw
    exact hv hw)
  let f : ℂ →ₗ[ℂ] V := LinearMap.toSpanSingleton ℂ V v
  have hf : Function.Bijective f :=
    ⟨smul_left_injective ℂ hv, fun w ↦ Submodule.mem_span_singleton.mp
      (show w ∈ L.toSubmodule from hL.symm ▸ (show w ∈ (⊤ : Subrepresentation ρ).toSubmodule from
        Submodule.mem_top))⟩
  refine ⟨Representation.Equiv.mk (LinearEquiv.ofBijective f hf) ?_⟩
  intro g
  apply LinearMap.ext
  intro z
  change ((χ g : ℂ) • z) • v = ρ g (z • v)
  rw [hχ, smul_smul, smul_eq_mul]

end Langlands.RealCoveringGroups

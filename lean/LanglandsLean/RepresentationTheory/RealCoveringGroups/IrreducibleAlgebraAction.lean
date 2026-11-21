import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimpleArtinianModuleUniqueness
import Mathlib.RepresentationTheory.Irreducible

/-! Simple algebra modules determined by irreducible group restrictions. -/

noncomputable section

open Representation
open scoped MonoidAlgebra

namespace Langlands.RealCoveringGroups

variable {k A G M N : Type*} [Field k] [Ring A] [Algebra k A] [Group G]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- An irreducible group restriction makes the ambient algebra module simple. -/
theorem isSimpleModule_of_irreducible_group_action
    (a : G →* A) (ρ : Representation k G M) [IsIrreducible ρ]
    (hρ : ∀ g x, ρ g x = a g • x) : IsSimpleModule A M := by
  letI : Nontrivial ρ.asModule := IsSimpleModule.nontrivial k[G] _
  letI : Nontrivial M := (Representation.asModuleEquiv ρ).symm.toEquiv.nontrivial
  letI : Nontrivial (Submodule A M) := nontrivial_of_ne ⊥ ⊤ (by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : M)
    have hm : v ∈ (⊥ : Submodule A M) := by rw [h]; exact Submodule.mem_top
    exact hv hm)
  rw [isSimpleModule_iff]
  apply IsSimpleOrder.of_forall_eq_top
  intro U hU
  let E : Subrepresentation ρ :=
    { toSubmodule := U.restrictScalars k
      apply_mem_toSubmodule := fun g {x} hx ↦ by
        rw [hρ]
        exact U.smul_mem (a g) hx }
  have hE : E ≠ ⊥ := by
    intro h
    apply hU
    apply (Submodule.eq_bot_iff U).mpr
    intro x hx
    have hm : x ∈ E := hx
    rw [h] at hm
    exact hm
  have ht : E = ⊤ := (eq_bot_or_eq_top E).resolve_left hE
  apply top_unique
  intro x _
  have hm : x ∈ E := by rw [ht]; trivial
  exact hm

/-- An algebra-linear equivalence intertwines every compatible group action. -/
def representationEquiv_of_algebraLinearEquiv
    (a : G →* A) (ρ : Representation k G M) (σ : Representation k G N)
    (hρ : ∀ g x, ρ g x = a g • x) (hσ : ∀ g x, σ g x = a g • x)
    (e : M ≃ₗ[A] N) : ρ.Equiv σ := by
  refine Representation.Equiv.mk (e.restrictScalars k) ?_
  intro g
  apply LinearMap.ext
  intro x
  change e (ρ g x) = σ g (e x)
  rw [hρ, e.map_smul, hσ]

/-- Over a simple Artinian algebra, irreducible restrictions determine
the compatible full group representation up to equivalence. -/
theorem nonempty_representationEquiv_of_simple_artinian_restrictions
    [IsSimpleRing A] [IsArtinianRing A]
    {H : Type*} [Group H] (i : H →* G) (a : G →* A)
    (ρ : Representation k G M) (σ : Representation k G N)
    [IsIrreducible (ρ.comp i)] [IsIrreducible (σ.comp i)]
    (hρ : ∀ g x, ρ g x = a g • x) (hσ : ∀ g x, σ g x = a g • x) :
    Nonempty (ρ.Equiv σ) := by
  letI : IsSimpleModule A M := isSimpleModule_of_irreducible_group_action
    (a.comp i) (ρ.comp i) (fun h x ↦ hρ (i h) x)
  letI : IsSimpleModule A N := isSimpleModule_of_irreducible_group_action
    (a.comp i) (σ.comp i) (fun h x ↦ hσ (i h) x)
  obtain ⟨e⟩ := nonempty_linearEquiv_of_simple_artinian A M N
  exact ⟨representationEquiv_of_algebraLinearEquiv a ρ σ hρ hσ e⟩

end Langlands.RealCoveringGroups

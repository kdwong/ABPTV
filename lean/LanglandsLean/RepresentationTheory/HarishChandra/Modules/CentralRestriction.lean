import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralPart

/-! # Restricting an arbitrary module to a central section -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g g₁ : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing g₁] [LieAlgebra ℂ g₁]
  {P₁ : HarishChandraPair K g₁} {P : HarishChandraPair K g}
  {r : g₁ →ₗ⁅ℂ⁆ g} {j : g →ₗ⁅ℂ⁆ g₁}

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ End ℂ V} {σ₁ : g₁ →ₗ⁅ℂ⁆ End ℂ V}

private theorem transport_differential {G₁ G : ComplexAffineGroup K} (he : G₁ = G)
    (T : G.Lie → End ℂ V) (h : ∀ Z, G₁.HasDifferential ρ Z (T (he ▸ Z))) :
    ∀ Z, G.HasDifferential ρ Z (T Z) := by
  subst G
  exact h

/-- Restriction along the Lie section preserves the compact action and differential.

Blueprint: harish_chandra.central_restriction
-/
theorem IsCentralSplitting.restrict (h : IsCentralSplitting P₁ P r j)
    (h₁ : IsGKModule P₁ ρ σ₁) : IsGKModule P ρ (σ₁.comp j) := by
  refine ⟨?_,?_,?_⟩
  · rw [← h.group]
    exact h₁.1
  · intro k X v
    rw [LieHom.comp_apply,LieHom.comp_apply,h₁.2.1,h.equivariant]
  refine transport_differential h.group (fun Z ↦ σ₁ (j (P.embedding Z))) ?_
  intro Z
  rw [← h.compact,h.preserves]
  exact h₁.2.2 Z

/-- The restriction of a compatible character is compatible.

Blueprint: harish_chandra.central_restriction
-/
theorem IsCentralSplitting.restrict_character (h : IsCentralSplitting P₁ P r j)
    (ν : LieCharacter ℂ g₁) (hν : ∀ k X, ν (P₁.adjoint k X) = ν X)
    (hν₀ : ∀ Y, ν (P₁.embedding Y) = 0) :
    (∀ k X, ν (j (P.adjoint k X)) = ν (j X)) ∧ ∀ Y, ν (j (P.embedding Y)) = 0 := by
  refine ⟨fun k X ↦ by rw [← h.equivariant,hν],?_⟩
  have he {G₁ G : ComplexAffineGroup K} (e : G₁ = G) (p : G.Lie → Prop)
      (hp : ∀ Y : G₁.Lie, p (e ▸ Y)) : ∀ Y, p Y := by subst G; exact hp
  refine he h.group (fun Y ↦ ν (j (P.embedding Y)) = 0) ?_
  intro Z
  rw [← h.compact,h.preserves,hν₀]

/-- Removing a common scalar summand preserves irreducibility.

Blueprint: harish_chandra.central_restriction
-/
theorem central_simple_restrict (r : g₁ →ₗ⁅ℂ⁆ g) (c : LieCharacter ℂ g₁)
    (h : (joint ρ (centralAction r c σ)).IsIrreducible) : (joint ρ σ).IsIrreducible := by
  have : Nontrivial (Subrepresentation (joint ρ σ)) := by
    refine ⟨⟨⊥,⊤,fun he ↦
      (bot_ne_top : (⊥ : Subrepresentation (joint ρ (centralAction r c σ))) ≠ ⊤) ?_⟩⟩
    have hh := congrArg Subrepresentation.toSubmodule he
    exact Subrepresentation.toSubmodule_injective hh
  constructor
  intro S
  let T : Subrepresentation (joint ρ (centralAction r c σ)) :=
    stable S.toSubmodule (fun k _ hv ↦ S.apply_mem_toSubmodule (FreeMonoid.of (.inl k)) hv)
      (fun X v hv ↦ S.toSubmodule.add_mem
        (S.apply_mem_toSubmodule (FreeMonoid.of (.inr (r X))) hv) (S.toSubmodule.smul_mem _ hv))
  rcases eq_bot_or_eq_top T with hT|hT <;>
    have he := congrArg Subrepresentation.toSubmodule hT
  · exact Or.inl (Subrepresentation.toSubmodule_injective he)
  · exact Or.inr (Subrepresentation.toSubmodule_injective he)

end Langlands.HarishChandra

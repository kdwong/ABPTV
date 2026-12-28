import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.CentralSystem
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardFiniteness

/-! # The image and the universal quotient after scalar extension -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g g₁ V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [LieRing g₁] [LieAlgebra ℂ g₁]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
  {σ : g →ₗ⁅ℂ⁆ End ℂ V} {δ : g →ₗ⁅ℂ⁆ End ℂ W}
  {r : g₁ →ₗ⁅ℂ⁆ g}

variable (hr : Function.Surjective r) (c : LieCharacter ℂ g₁) (T : Hom ρ σ τ δ)

include hr

/-- The greatest proper kernel after adding scalar operators.

Blueprint: harish_chandra.central_image
-/
theorem central_greatest
    (hk : IsGreatest {S : Subrepresentation (joint ρ σ) | S ≠ ⊤} (T.ker _ _)) :
    IsGreatest {S : Subrepresentation (joint ρ (centralAction r c σ)) | S ≠ ⊤}
      ((centralHom r c T).ker _ _) := by
  constructor
  · intro h
    have he := congrArg Subrepresentation.toSubmodule h
    exact hk.1 (Subrepresentation.toSubmodule_injective he)
  intro S hS
  have hn : descendSubmodule hr S ≠ ⊤ := by
    intro h
    have he := congrArg Subrepresentation.toSubmodule h
    exact hS (Subrepresentation.toSubmodule_injective he)
  exact fun _ hv ↦ hk.2 hn hv

/-- The least nonzero image after adding scalar operators.

Blueprint: harish_chandra.central_image
-/
theorem central_least
    (hi : IsLeast {S : Subrepresentation (joint τ δ) | S ≠ ⊥} (T.range _ _)) :
    IsLeast {S : Subrepresentation (joint τ (centralAction r c δ)) | S ≠ ⊥}
      ((centralHom r c T).range _ _) := by
  constructor
  · intro h
    have he := congrArg Subrepresentation.toSubmodule h
    exact hi.1 (Subrepresentation.toSubmodule_injective he)
  intro S hS
  have hn : descendSubmodule hr S ≠ ⊥ := by
    intro h
    have he := congrArg Subrepresentation.toSubmodule h
    exact hS (Subrepresentation.toSubmodule_injective he)
  exact fun _ hv ↦ hi.2 hn hv

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1300000 in
/-- The universal quotient and the full space of intertwiners.

Blueprint: harish_chandra.central_image
-/
theorem central_image {P : HarishChandraPair K g₁}
    (h : IsGKModule P ρ (centralAction r c σ))
    (h' : IsGKModule P τ (centralAction r c δ))
    (ha : P.group.FiniteMultiplicities ρ)
    (hk : IsGreatest {S : Subrepresentation (joint ρ σ) | S ≠ ⊤} (T.ker _ _))
    (hi : IsLeast {S : Subrepresentation (joint τ δ) | S ≠ ⊥} (T.range _ _))
    (hu : ∀ U : Hom ρ σ τ δ, ∃! z : ℂ, U = z • T) :
    let F := centralHom r c T
    IsGreatest {S : Subrepresentation (joint ρ (centralAction r c σ)) | S ≠ ⊤} (F.ker _ _) ∧
    IsLeast {S : Subrepresentation (joint τ (centralAction r c δ)) | S ≠ ⊥} (F.range _ _) ∧
    (F.range _ _).toRepresentation.IsIrreducible ∧
    (∀ U : Hom ρ (centralAction r c σ) τ (centralAction r c δ), ∃! z : ℂ, U = z • F) ∧
    IsHarishChandraModule P ρ (centralAction r c σ) ∧
    harishChandra P (GK.submodule (X := ofActions h') (F.range _ _)) ∧
    ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
      (π : Representation ℂ (FreeMonoid (K ⊕ g₁)) Z), π.IsIrreducible →
      ∀ f : IntertwiningMap (joint ρ (centralAction r c σ)) π, Function.Surjective f →
        ∃! α : Representation.Equiv π (F.range _ _).toRepresentation,
          ∀ v, (α (f v)).val = F v := by
  let F := centralHom r c T
  have hm := central_greatest hr c T hk
  refine ⟨hm,central_least hr c T hi,irreducible_range F hm,
    fun U ↦ central_line hr T U (hu _),harish_chandra_of_greatest h ha _ hm,
    harish_chandra_range h ha (ofActions h') F hm,?_⟩
  intro Z _ _ π hir f hf
  exact equiv_range_of_simple_quotient F hm f hf

end Langlands.HarishChandra

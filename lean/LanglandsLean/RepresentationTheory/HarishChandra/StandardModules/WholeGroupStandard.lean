import LanglandsLean.RepresentationTheory.HarishChandra.Induction.IdentityInduction
import LanglandsLean.RepresentationTheory.HarishChandra.Families.IdentitySystem
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.HeadRange

/-! # The empty set of relative roots -/

noncomputable section

open Langlands.RealCoveringGroups Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g E Ω : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] {P : HarishChandraPair K g}
  {τ : Representation ℂ K E}

namespace Parabolic

variable [AddCommGroup Ω] [Module ℂ Ω]
  {ι J : Type*} {d : g →ₗ⁅ℂ⁆ End ℂ E}

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- No root, Iwasawa or exponent condition is required for the whole parabolic.

Blueprint: harish_chandra.whole_group_standard
-/
theorem whole_group_standard [(joint τ d).IsIrreducible]
    (h : IsGKModule P τ d) (ha : P.group.FiniteMultiplicities τ)
    (ν : Ω → LieCharacter ℂ g) (hν : ∀ z k X, ν z (P.adjoint k X) = ν z X)
    (hν₀ : ∀ z Y, ν z (P.embedding Y) = 0) (C : J → Finset ι) (w o : Ω) :
    let σ := fun z ↦ centralAction LieHom.id (ν z) d
    let V := ofActions ((identity_compact_family h ν hν hν₀).compatible o)
    let T := IntertwiningMap.id (joint τ (σ o))
    (joint τ (σ o)).IsIrreducible ∧ IsHarishChandraModule P τ (σ o) ∧
      IsStandardSystem τ (fun _ ↦ σ) C w o (fun _ _ ↦ T) ∧
      (∀ U : Hom τ (σ o) τ (σ o), ∃! c : ℂ, U = c • T) ∧
      V.radical = ⊥ ∧ V.socle = ⊤ ∧
      (∃! f : Representation.Equiv V.head.obj.ρ V.socle.toRepresentation,
        ∀ v, (f ((GK.projection (X := V) V.radical).hom.hom v)).val = v) ∧
      ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
        (π : Representation ℂ (FreeMonoid (K ⊕ g)) Z), π.IsIrreducible →
        ∀ f : IntertwiningMap (joint τ (σ o)) π, Function.Surjective f →
          ∃! α : Representation.Equiv π (T.range _ _).toRepresentation,
            ∀ v, (α (f v)).val = v := by
  intro σ V T
  have hi : (joint τ (σ o)).IsIrreducible :=
    central_simple (fun X ↦ ⟨X,rfl⟩ : Function.Surjective (LieHom.id : g →ₗ⁅ℂ⁆ g)) (ν o)
  have ht := (identity_compact_family h ν hν hν₀).compatible o
  obtain ⟨hs,hu⟩ := identity_system (σ := σ) C w o ht ha
  have hK : T.ker _ _ = ⊥ := Subrepresentation.toSubmodule_injective
    (LinearMap.ker_eq_bot.mpr (fun _ _ hv ↦ hv))
  have hR : T.range _ _ = ⊤ := Subrepresentation.toSubmodule_injective
    (LinearMap.range_eq_top.mpr (fun v ↦ ⟨v,rfl⟩))
  have hk : IsGreatest {S : Subrepresentation (joint τ (σ o)) | S ≠ ⊤} (T.ker _ _) := by
    rw [hK]
    exact ⟨bot_ne_top,fun S hS ↦ ((eq_bot_or_eq_top S).resolve_right hS).le⟩
  have hr : IsLeast {S : Subrepresentation (joint τ (σ o)) | S ≠ ⊥} (T.range _ _) := by
    rw [hR]
    exact ⟨top_ne_bot,fun S hS ↦ ((eq_bot_or_eq_top S).resolve_left hS).ge⟩
  refine ⟨hi,harish_chandra_of_greatest ht ha _ hk,hs,hu,
    (V.radical_eq _ hk).trans hK,(V.socle_eq _ hr).trans hR,
    (V.head_socle V T hk hr).2.2,?_⟩
  intro Z _ _ π hπ f hf
  exact equiv_range_of_simple_quotient T hk f hf

end Parabolic

end Langlands.HarishChandra

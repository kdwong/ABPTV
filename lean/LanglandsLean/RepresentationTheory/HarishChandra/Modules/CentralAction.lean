import LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedInduction

/-! # A common scalar character on a family of actions -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g g₁ V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [LieRing g₁] [LieAlgebra ℂ g₁]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
  {σ : g →ₗ⁅ℂ⁆ End ℂ V} {δ : g →ₗ⁅ℂ⁆ End ℂ W}
  (r : g₁ →ₗ⁅ℂ⁆ g) (c : LieCharacter ℂ g₁)

/-- The action inflated through a Lie homomorphism and twisted by a character.

Blueprint: harish_chandra.central_action
-/
def centralAction (σ : g →ₗ⁅ℂ⁆ End ℂ V) : g₁ →ₗ⁅ℂ⁆ End ℂ V where
  toFun Y := σ (r Y) + c Y • LinearMap.id
  map_add' X Y := by simp only [map_add, add_smul]; abel
  map_smul' t Y := by simp only [map_smul, smul_add, smul_smul, smul_eq_mul, RingHom.id_apply]
  map_lie' {X Y} := by
    rw [r.map_lie, σ.map_lie, lieCharacter_apply_lie]
    apply LinearMap.ext
    intro v
    simp only [Ring.lie_def, LinearMap.sub_apply, End.mul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul, smul_add, add_zero, zero_smul]
    rw [smul_comm (c Y) (c X)]
    abel

/-- The scalar terms agree on the two sides of an intertwining map.

Blueprint: harish_chandra.central_action
-/
theorem central_lie {T : V →ₗ[ℂ] W} (h : ∀ Y v, T (σ Y v) = δ Y (T v)) (X v) :
    T (centralAction r c σ X v) = centralAction r c δ X (T v) := by
  change T (σ (r X) v + c X • v) = δ (r X) (T v) + c X • T v
  rw [map_add,map_smul,h]

/-- Inflation on morphisms.

Blueprint: harish_chandra.central_action
-/
def centralHom (T : Hom ρ σ τ δ) : Hom ρ (centralAction r c σ) τ (centralAction r c δ) :=
  mkHom T.toLinearMap (fun k v ↦ T.isIntertwining _ _ (FreeMonoid.of (.inl k)) v)
    (central_lie r c (T := T.toLinearMap) (Hom.lie T))

variable {r c}

/-- Descent of infinitesimal equivariance.

Blueprint: harish_chandra.central_action
-/
theorem descend_lie (hr : Function.Surjective r) {T : V →ₗ[ℂ] W}
    (h : ∀ X v, T (centralAction r c σ X v) = centralAction r c δ X (T v)) (Y v) :
    T (σ Y v) = δ Y (T v) := by
  obtain ⟨X,rfl⟩ := hr Y
  have he : T (σ (r X) v + c X • v) = δ (r X) (T v) + c X • T v := h X v
  rwa [map_add,map_smul,add_left_inj] at he

/-- The inverse to inflation on morphisms.

Blueprint: harish_chandra.central_action
-/
def descendHom (hr : Function.Surjective r)
    (T : Hom ρ (centralAction r c σ) τ (centralAction r c δ)) : Hom ρ σ τ δ :=
  mkHom T.toLinearMap (fun k v ↦ T.isIntertwining _ _ (FreeMonoid.of (.inl k)) v)
    (descend_lie hr (T := T.toLinearMap) (c := c) (Hom.lie T))

/-- The same invariant subspace before inflation.

Blueprint: harish_chandra.central_action
-/
def descendSubmodule (hr : Function.Surjective r)
    (S : Subrepresentation (joint ρ (centralAction r c σ))) : Subrepresentation (joint ρ σ) :=
  stable S.toSubmodule (fun k _ hv ↦ S.apply_mem_toSubmodule (FreeMonoid.of (.inl k)) hv)
    (fun Y v hv ↦ by
      obtain ⟨X,rfl⟩ := hr Y
      have hs : σ (r X) v + c X • v ∈ S.toSubmodule :=
        S.apply_mem_toSubmodule (FreeMonoid.of (.inr X)) hv
      exact (S.toSubmodule.add_mem_iff_left (S.toSubmodule.smul_mem _ hv)).mp hs)

/-- Inflating a simple module through a surjection preserves simplicity.

Blueprint: harish_chandra.central_action
-/
theorem central_simple (hr : Function.Surjective r) (c : LieCharacter ℂ g₁)
    [(joint ρ σ).IsIrreducible] : (joint ρ (centralAction r c σ)).IsIrreducible := by
  have : Nontrivial (Subrepresentation (joint ρ (centralAction r c σ))) := by
    refine ⟨⟨⊥,⊤,fun h ↦ (bot_ne_top : (⊥ : Subrepresentation (joint ρ σ)) ≠ ⊤) ?_⟩⟩
    have eq := congrArg Subrepresentation.toSubmodule h
    exact Subrepresentation.toSubmodule_injective eq
  constructor
  intro S
  rcases eq_bot_or_eq_top (descendSubmodule hr S) with h|h <;>
    have he := congrArg Subrepresentation.toSubmodule h
  · exact Or.inl (Subrepresentation.toSubmodule_injective he)
  · exact Or.inr (Subrepresentation.toSubmodule_injective he)

end Langlands.HarishChandra

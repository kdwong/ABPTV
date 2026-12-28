import LanglandsLean.RepresentationTheory.HarishChandra.Induction.PairInduction
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Subquotient
import Mathlib.Algebra.Lie.Character
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Tactic.Abel

/-! # Ordinary normalized induction from a Levi quotient

For the parabolic pair the compact group is the compact Levi group H.
The map r is the projection of the parabolic algebra onto the Levi algebra.
These constructions apply to any such projection and character.
-/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  (r : p →ₗ⁅ℂ⁆ l) (ν : LieCharacter ℂ l)
  (τ : Representation ℂ H E) (d : l →ₗ⁅ℂ⁆ Module.End ℂ E)

/-- Half the trace of the adjoint action on the kernel of the Levi projection.

Blueprint: harish_chandra.normalized_induction
-/
def halfTrace : LieCharacter ℂ p := by
  let a := LieModule.toEnd ℂ p r.ker
  refine ⟨(1 / 2 : ℂ) • (LinearMap.trace ℂ r.ker).comp a.toLinearMap, ?_⟩
  intro X Y
  change (1 / 2 : ℂ) • LinearMap.trace ℂ r.ker (a ⁅X, Y⁆) = ⁅_, _⁆
  rw [a.map_lie, LinearMap.trace_lie, smul_zero, Ring.lie_def, mul_comm, sub_self]

/-- Inflation from the Levi with the character ν and the half-density twist.

Blueprint: harish_chandra.normalized_induction
-/
def action : p →ₗ⁅ℂ⁆ Module.End ℂ E where
  toFun Y := d (r Y) + (ν (r Y) + halfTrace r Y) • LinearMap.id
  map_add' X Y := by simp only [map_add, add_smul]; abel
  map_smul' c Y := by simp only [map_smul, smul_add, smul_smul, smul_eq_mul, mul_add, RingHom.id_apply]
  map_lie' {X Y} := by
    rw [r.map_lie, d.map_lie, lieCharacter_apply_lie, lieCharacter_apply_lie]
    apply LinearMap.ext
    intro v
    simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul, smul_add, add_zero, zero_smul]
    rw [smul_comm (ν (r Y) + halfTrace r Y) (ν (r X) + halfTrace r X)]
    abel

/-- Inflating and twisting cannot split the irreducible inducing module.

Blueprint: harish_chandra.normalized_induction
-/
theorem irreducible (hr : Function.Surjective r) [hi : (joint τ d).IsIrreducible] :
    (joint τ (action r ν d)).IsIrreducible := by
  have hn : Nontrivial (Subrepresentation (joint τ (action r ν d))) := by
    refine ⟨⟨⊥, ⊤, fun he ↦ (bot_ne_top : (⊥ : Subrepresentation (joint τ d)) ≠ ⊤) ?_⟩⟩
    have eq := congrArg Subrepresentation.toSubmodule he
    exact Subrepresentation.toSubmodule_injective eq
  constructor
  intro S
  have hK (k : H) : S.toSubmodule ≤ S.toSubmodule.comap (τ k) :=
    fun _ hv ↦ S.apply_mem_toSubmodule (FreeMonoid.of (.inl k)) hv
  have hL (X : l) : S.toSubmodule ≤ S.toSubmodule.comap (d X) := by
    obtain ⟨Y, rfl⟩ := hr X
    intro v hv
    have hs : d (r Y) v + (ν (r Y) + halfTrace r Y) • v ∈ S.toSubmodule :=
      S.apply_mem_toSubmodule (FreeMonoid.of (.inr Y)) hv
    exact (S.toSubmodule.add_mem_iff_left (S.toSubmodule.smul_mem _ hv)).mp hs
  rcases eq_bot_or_eq_top (stable S.toSubmodule hK hL) with h | h <;>
    have he := congrArg Subrepresentation.toSubmodule h
  · exact Or.inl (Subrepresentation.toSubmodule_injective he)
  · exact Or.inr (Subrepresentation.toSubmodule_injective he)

/-- The simultaneous inclusion on group and Lie generators of the parabolic pair.

Blueprint: harish_chandra.normalized_induction
-/
def inclusion (i : H →* K) (j : p →ₗ⁅ℂ⁆ g) : FreeMonoid (H ⊕ p) →* FreeMonoid (K ⊕ g) :=
  FreeMonoid.map (Sum.map i j)

/-- Ordinary normalized parabolic induction in the algebraic pair category.

Blueprint: harish_chandra.normalized_induction
-/
def induction (P : HarishChandraPair K g) (i : H →* K) (j : p →ₗ⁅ℂ⁆ g) :=
  PairInduction.induced P (inclusion i j) (joint τ (action r ν d))

end Langlands.HarishChandra.Parabolic

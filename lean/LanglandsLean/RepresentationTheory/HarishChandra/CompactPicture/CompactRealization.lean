import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactRestriction

/-! # Comparison of parabolic induction with the compact realization -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Representation

namespace Langlands.HarishChandra.Parabolic

open PairInduction

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K p l g V E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- An H-equivariant regular function on K taking values in a
finite-dimensional subspace of the algebraic inducing module.

Blueprint: harish_chandra.compact_realization
-/
structure IsCompactSection (G : ComplexAffineGroup K) (i : H →* K)
    (τ : Representation ℂ H E) (f : K → E) : Prop where
  equivariant : ∀ h k, f (i h * k) = τ h (f k)
  finite : ∃ U : Submodule ℂ E, Module.Finite ℂ U ∧ ∀ k, f k ∈ U
  regular : ∀ b : Module.Dual ℂ E, G.Regular (fun k ↦ b (f k))

variable (h : IsGKModule P ρ σ) (i : H →* K) (τ : Representation ℂ H E)

include h in
/-- The compact translates of a vector give a regular section.

Blueprint: harish_chandra.compact_realization
-/
theorem compact_section (a : V →ₗ[ℂ] E) (ha : ∀ k v, a (ρ (i k) v) = τ k (a v))
    (v : V) : IsCompactSection P.group i τ (fun k ↦ a (ρ k v)) := by
  constructor
  · intro h k
    rw [map_mul, Module.End.mul_apply, ha]
  · obtain ⟨S, hv, hS⟩ := h.1.1 v
    let b := a.comp S.toSubmodule.subtype
    exact ⟨LinearMap.range b, Module.Finite.range b,
      fun k ↦ ⟨⟨_, S.apply_mem_toSubmodule k hv⟩, rfl⟩⟩
  · intro b
    exact h.1.2 v (b.comp a)

variable (j : p →ₗ⁅ℂ⁆ g) (r : p →ₗ⁅ℂ⁆ l)
  (ν : LieCharacter ℂ l) (d : l →ₗ⁅ℂ⁆ Module.End ℂ E)

set_option quotPrecheck false
local notation "I" => (induction r ν τ d P i j)
local notation "M" => (joint τ (action r ν d))
local notation "J" => (inclusion i j)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- For any realization with the specified compact sections, evaluation
identifies it with the right adjoint induction.

Blueprint: harish_chandra.compact_realization
-/
theorem bijective_of_compact (hs : ∀ Y, ∃ X Z, Y = j X + P.embedding Z)
    (a : IntertwiningMap ((joint ρ σ).comp J) M)
    (hi : ∀ v, (∀ k, a (ρ k v) = 0) → v = 0)
    (hf : ∀ f, IsCompactSection P.group i τ f → ∃ v, ∀ k, a (ρ k v) = f k) :
    Function.Bijective (lift P J M (relations_joint h) a) := by
  let ev : (I).obj →ₗ[ℂ] E := (evaluation P J M).toLinearMap
  let T := lift P J M (relations_joint h) a
  have ht (k : K) (v : V) : ev ((I).compact k (T v)) = a (ρ k v) := by
    have he : T (ρ k v) = (I).compact k (T v) :=
      T.isIntertwining _ _ (FreeMonoid.of (.inl k)) v
    rw [← he]
    exact evaluation_lift _ _ _ _ _ _
  constructor
  · intro v w he
    refine sub_eq_zero.mp (hi _ fun k ↦ ?_)
    rw [map_sub, map_sub, ← ht, ← ht]
    change T v = T w at he
    rw [he, sub_self]
  intro y
  have hk (k : H) (v : (I).obj) : ev ((I).compact (i k) v) = τ k (ev v) :=
    (evaluation P J M).isIntertwining _ _ (FreeMonoid.of (.inl k)) v
  obtain ⟨v, hv⟩ := hf _ (compact_section (I).compatible i τ ev hk y)
  refine ⟨v, sub_eq_zero.mp ?_⟩
  refine compact_separation (I).compatible j hs ev ?_ ?_ (T v - y) ?_
  · intro Y w hw
    have he : ev ((I).differential (j Y) w) = action r ν d Y (ev w) :=
      (evaluation P J M).isIntertwining _ _ (FreeMonoid.of (.inr Y)) w
    rw [he, hw, map_zero]
  · intro w hw
    rw [GK.joint_eq] at hw
    exact eq_zero_of_evaluation P J M w hw
  · intro k
    rw [map_sub, map_sub, ht, hv, sub_self]

end Langlands.HarishChandra.Parabolic

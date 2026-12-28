import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactBilinear
import LanglandsLean.RepresentationTheory.HarishChandra.Jets.FirstDerivative
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.BracketEvaluation

/-! # Algebraic construction of the action on compact sections -/

noncomputable section

open Langlands.RealCoveringGroups
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.CompactInduction

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] additive

variable {H K p g E : Type*} [Group H] [Group K] [LieRing p] [LieAlgebra ℂ p]
  [LieRing g] [LieAlgebra ℂ g] [AddCommGroup E] [Module ℂ E]
  (P : HarishChandraPair K g) (i : H →* K) (τ : Representation ℂ H E)
  (j : p →ₗ⁅ℂ⁆ g) (d : p →ₗ⁅ℂ⁆ Module.End ℂ E)

set_option quotPrecheck false
local notation "C" => (space P.group i τ).toSubmodule
local notation "R₀" => (space P.group i τ).toRepresentation
local notation "ev" => (evaluation P.group i τ)
local notation "hr" => (rational P.group i τ)

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The compact representation has a unique extension to the pair with
the prescribed infinitesimal action at the identity.

Blueprint: harish_chandra.compact_extension
-/
theorem existsUnique_action (hs : ∀ A, ∃ Y Z, A = j Y + P.embedding Z)
    (ha : ∀ Y Z, j Y = P.embedding Z →
      ∀ v, d Y (ev v) = ev (compactDifferential hr Z v))
    (hc : ∀ k Y, ∃ W, j W = P.adjoint (i k) (j Y) ∧ ∀ x, d W (τ k x) = τ k (d Y x)) :
    ∃! σ : g →ₗ⁅ℂ⁆ Module.End ℂ C, IsGKModule P R₀ σ ∧
      ∀ Y v, ev (σ (j Y) v) = d Y (ev v) := by
  obtain ⟨D, hD, _⟩ := first_derivative (P := P) hr j hs d (ev).toLinearMap ha
  have he (k : H) (v : C) : ev (R₀ (i k) v) = τ k (ev v) := (ev).isIntertwining _ _ k v
  have hcov := first_derivative_covariant (P := P) hr j hs d (ev).toLinearMap i τ he hc D hD
  obtain ⟨L, hL, hK⟩ := lift_bilinear i τ P.rational hr D hcov
  have evalD (Y : p) (Z : P.group.Lie) (v : C) :
      D (j Y + P.embedding Z) v = d Y (ev v) + ev (compactDifferential hr Z v) := hD Y Z v
  have hk (Z : P.group.Lie) : L (P.embedding Z) = compactDifferential hr Z := by
    refine LinearMap.ext fun v ↦ ext P.group i τ fun k ↦ ?_
    obtain ⟨W, hw, hw'⟩ := P.equivariant k Z
    rw [hK, hL, ← hw', ← compactDifferential_conjugate hr k Z W hw]
    simpa only [map_zero, zero_add, LinearMap.zero_apply] using evalD 0 W (R₀ k v)
  have hp (Y : p) (v : C) : ev (L (j Y) v) = d Y (ev v) := by
    rw [hL]
    simpa only [map_zero, add_zero, LinearMap.zero_apply] using evalD Y 0 v
  let σ : g →ₗ⁅ℂ⁆ Module.End ℂ C :=
    ⟨L, fun {A B} ↦ bracket_of_evaluation (P := P) hr j hs d (ev).toLinearMap
      (separates P.group i τ) L hK hk hp A B⟩
  refine ⟨σ, ⟨⟨hr, hK, fun Z ↦ ?_⟩, hp⟩, ?_⟩
  · change P.group.HasDifferential R₀ Z (L (P.embedding Z))
    rw [hk]
    exact compactDifferential_spec hr Z
  · rintro σ' ⟨hσ, hp'⟩
    have hq (A : g) (v : C) : ev (σ' A v) = D A v := by
      obtain ⟨Y, Z, rfl⟩ := hs A
      have hz := P.group.differential_unique (hσ.2.2 Z) (compactDifferential_spec hr Z)
      rw [hD, map_add, LinearMap.add_apply, map_add, hp', hz]
      rfl
    refine LieHom.ext fun A ↦ LinearMap.ext fun v ↦ ext P.group i τ fun k ↦ ?_
    change ev (R₀ k (σ' A v)) = ev (R₀ k (L A v))
    rw [hσ.2.1, hK, hq, hL]

/-- Evaluation for the two actions together is a parabolic morphism.

Blueprint: harish_chandra.compact_extension
-/
def parabolic_evaluation (σ : g →ₗ⁅ℂ⁆ Module.End ℂ C)
    (h : ∀ Y v, ev (σ (j Y) v) = d Y (ev v)) :
    IntertwiningMap ((joint R₀ σ).comp (Parabolic.inclusion i j)) (joint τ d) where
  toLinearMap := (ev).toLinearMap
  isIntertwining' w := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply]
    induction w using FreeMonoid.inductionOn generalizing v with
    | one => simp
    | of u =>
      cases u with
      | inl k => exact (ev).isIntertwining _ _ k v
      | inr Y => exact h Y v
    | mul a b ha hb =>
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]

end Langlands.HarishChandra.CompactInduction

import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactValues
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.ParabolicDuality
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicTraces

/-! # The contragredient for the algebraic right adjoint -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)
open scoped TensorProduct

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {K H g p l E : Type*} [Group K] [Group H]
  [LieRing g] [LieAlgebra ℂ g] [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l]
  [AddCommGroup E] [Module ℂ E] (P : HarishChandraPair K g) {M : HarishChandraPair H l}
  (i : H →* K) (j : p →ₗ⁅ℂ⁆ g) (r : p →ₗ⁅ℂ⁆ l) (t : l →ₗ⁅ℂ⁆ p) (ν : LieCharacter ℂ l)
  {η : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E} (hη : IsGKModule M η d)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

local notation "X" => (induction r ν η d P i j)
local notation "Y" => (induction r (dualCharacter ν) (dual η) (dualLie hη) P i j)
local notation "F" => (finitePart (X).compact.dual).toSubmodule
local notation "p₀" => (compact_evaluation P i j r ν η d)
local notation "p'" => (compact_evaluation P i j r (dualCharacter ν) (dual η) (dualLie hη))
local notation "Xdual" => (joint (dual (X).compact) (dualLie (X).compatible))

/-- For the two actual inductions the compact average identifies induction
from the dual inducing data with the finite contragredient.

Blueprint: harish_chandra.canonical_dual
-/
theorem canonical_dual (hη' : M.group.FiniteMultiplicities η)
    (φ : P.group.Coord →ₐ[ℂ] M.group.Coord)
    (hi : ∀ k a, M.group.point k (φ a) = P.group.point (i k) a)
    (u : g →ₗ[ℂ] p) (s : g →ₗ[ℂ] P.group.Lie) (ht : ∀ Z, r (t Z) = Z)
    (hs : ∀ D, D = j (u D) + P.embedding (s D)) (hu : ∀ A, u (j A) = A)
    (hc : ∀ D Z, s (P.embedding Z) = 0 → s (P.embedding ⁅s D,Z⁆) = ⁅s D,Z⁆)
    (hg : ∀ D, LinearMap.trace ℂ g (ad ℂ g D) = 0)
    (hk : ∀ Z, LinearMap.trace ℂ P.group.Lie (ad ℂ P.group.Lie Z) = 0)
    (hl : ∀ Z, LinearMap.trace ℂ l (ad ℂ l Z) = 0)
    (ha : ∀ C Z, j C = P.embedding Z → ∃ A, r C = M.embedding A ∧
      ν (r C) = 0 ∧ halfTrace r C = 0 ∧ ∀ f, M.group.tangent A (φ f) = P.group.tangent Z f)
    (hb : ∀ k C, ∃ W, j W = P.adjoint (i k) (j C) ∧ r W = M.adjoint k (r C) ∧
      ν (r W) = ν (r C) ∧ halfTrace r W = halfTrace r C) :
    ∃ a : Representation.Equiv (Y).obj.ρ Xdual,
      ∀ Q : Module.Dual ℂ ((Y).obj ⊗[ℂ] (X).obj),
        (∀ w v, Q (w ⊗ₜ[ℂ] v) = (p' w).val (p₀ v)) →
          ∀ z ∈ ((Y).compact.tprod (X).compact).invariants,
            TensorProduct.lift ((F).subtype.comp a.toLinearMap) z = Q z := by
  have hsum (A : g) : ∃ B Z, A = j B + P.embedding Z := ⟨_, _, hs A⟩
  have hreg := regular_restriction (G := P.group) (D := M.group) i φ hi
  have hxs := compact_evaluation_separates P i j r ν η d hsum
  have hys := compact_evaluation_separates P i j r (dualCharacter ν) (dual η) (dualLie hη) hsum
  have hxa : ∀ f, IsCompactSection P.group i η f → ∃ v, ∀ k, p₀ ((X).compact k v) = f k := by
    refine compact_values P i j r ν η d hη φ hi hsum ?_ ?_
    · intro B Z hz
      obtain ⟨A, hr, hn, ht', he⟩ := ha B Z hz
      exact ⟨A, hr, by rw [hn, ht', add_zero], he⟩
    · intro k B
      obtain ⟨W, hw, hr, hn, ht'⟩ := hb k B
      exact ⟨W, hw, hr, by rw [hn, ht']⟩
  have hya : ∀ f, IsCompactSection P.group i (dual η) f →
      ∃ w, ∀ k, p' ((Y).compact k w) = f k := by
    refine compact_values P i j r (dualCharacter ν) (dual η) (dualLie hη)
      (contragredient hη) φ hi hsum ?_ ?_
    · intro B Z hz
      obtain ⟨A, hr, hn, ht', he⟩ := ha B Z hz
      refine ⟨A, hr, ?_, he⟩
      change -ν (r B) + halfTrace r B = 0
      rw [hn, ht', neg_zero, add_zero]
    · intro k B
      obtain ⟨W, hw, hr, hn, ht'⟩ := hb k B
      refine ⟨W, hw, hr, ?_⟩
      change -ν (r W) + halfTrace r W = -ν (r B) + halfTrace r B
      rw [hn, ht']
  have hf := finite_multiplicities P i j r ν η d hsum hreg M.reductive hη'
  have htr := trace_compact r t P j u s ht hs hu hc hg hk hl
  obtain ⟨B, e, he, hB⟩ := induced_dual hη r ν (X).compatible (Y).compatible i j u s p₀ p'
    hη' hreg hxs hys hxa hya (compact_evaluation_lie P i j r ν η d)
    (compact_evaluation_lie P i j r (dualCharacter ν) (dual η) (dualLie hη)) hs htr hf
  let a : Representation.Equiv (Y).obj.ρ Xdual :=
    Representation.Equiv.mk e.toLinearEquiv (fun w ↦ by
      rw [← GK.joint_eq (Y)]
      exact e.isIntertwining' w)
  refine ⟨a, fun Q hQ z hz ↦ ?_⟩
  have he' : (F).subtype.comp a.toLinearMap = B :=
    LinearMap.ext fun w ↦ LinearMap.ext fun v ↦ he w v
  rw [he']
  exact hB Q hQ z hz

open PairInduction

/-- Evaluating the inverse of an induced realization, as a parabolic
morphism whose translates separate the full source.

Blueprint: harish_chandra.canonical_dual
-/
theorem dual_morphism {L U V : Type*} [Monoid L] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (J : L →* FreeMonoid (K ⊕ g))
    (τ : Representation ℂ L U) {π : Representation ℂ (FreeMonoid (K ⊕ g)) V}
    (a : Representation.Equiv (space P J τ).toRepresentation π) :
    ∃ δ : IntertwiningMap (π.comp J) τ,
      (∀ f, δ f = evaluation P J τ (a.symm f)) ∧ (∀ f, (∀ w, δ (π w f) = 0) → f = 0) := by
  let b := a.symm.toIntertwiningMap
  let c : IntertwiningMap (π.comp J) ((space P J τ).toRepresentation.comp J) :=
    ⟨b.toLinearMap, fun z ↦ b.isIntertwining' (J z)⟩
  refine ⟨(evaluation P J τ).comp c, fun _ ↦ rfl, fun f hf ↦ ?_⟩
  apply a.symm.injective
  rw [map_zero]
  refine eq_zero_of_evaluation P J τ (b f) fun w ↦ ?_
  rw [← b.isIntertwining]
  exact hf w

end Langlands.HarishChandra.Parabolic

import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InductionStages

/-! # Induction in stages for the algebraic right adjoints -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {K H C g p q b l m E : Type*} [Group K] [Group H] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [AddCommGroup E] [Module ℂ E]
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing b] [LieAlgebra ℂ b] [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]
  (P : HarishChandraPair K g) (i : H →* K) (n : C →* H)
  (j : q →ₗ⁅ℂ⁆ g) (y : b →ₗ⁅ℂ⁆ l)
  (c : p →ₗ⁅ℂ⁆ q) (s : p →ₗ⁅ℂ⁆ b) (r : q →ₗ⁅ℂ⁆ l) (z : b →ₗ⁅ℂ⁆ m)
  (η : LieCharacter ℂ l) (ν μ : LieCharacter ℂ m)
  (τ : Representation ℂ C E) (d : m →ₗ⁅ℂ⁆ Module.End ℂ E)
  (Q : HarishChandraPair H l) {M : HarishChandraPair C m}

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

local notation "I" => (induction (z.comp s) μ τ d P (i.comp n) (j.comp c))
local notation "q₀" => (compact_evaluation P (i.comp n) (j.comp c) (z.comp s) μ τ d)
local notation "U₀" => (induction z ν τ d Q n y)
local notation "V₀" => (induction r η (U₀).compact (U₀).differential P i j)
local notation "q₁" => (compact_evaluation P i j r η (U₀).compact (U₀).differential)
local notation "q₂" => (compact_evaluation Q n y z ν τ d)

/-- Evaluation at the two identities gives the canonical isomorphism
from the iterated normalized induction to the direct one.

Blueprint: harish_chandra.normalized_stages
-/
theorem normalized_stages [Module.Finite ℂ (z.comp s).ker] (hc : Function.Injective c)
    (e : (r.ker × z.ker) ≃ₗ[ℂ] (z.comp s).ker)
    (he : ∀ u, c (e (u,0)).val = u.val)
    (hs : ∀ u v, s (e (u,v)).val = v.val)
    (hr : ∀ A, r (c A) = y (s A))
    (hμ : ∀ A, μ (z (s A)) = η (r (c A)) + ν (z (s A)))
    (hg : ∀ A, ∃ X Z, A = j (c X) + P.embedding Z)
    (h : IsGKModule M τ d)
    (φ : P.group.Coord →ₐ[ℂ] Q.group.Coord)
    (hi : ∀ k a, Q.group.point k (φ a) = P.group.point (i k) a)
    (hs₁ : ∀ A, ∃ Y Z, A = j Y + P.embedding Z)
    (ha₁ : ∀ Y Z, j Y = P.embedding Z → ∃ A, r Y = Q.embedding A ∧
      η (r Y) + halfTrace r Y = 0 ∧ ∀ f, Q.group.tangent A (φ f) = P.group.tangent Z f)
    (hc₁ : ∀ k Y, ∃ W, j W = P.adjoint (i k) (j Y) ∧ r W = Q.adjoint k (r Y) ∧
      η (r W) + halfTrace r W = η (r Y) + halfTrace r Y)
    (ψ : Q.group.Coord →ₐ[ℂ] M.group.Coord)
    (hn : ∀ k a, M.group.point k (ψ a) = Q.group.point (n k) a)
    (hs₂ : ∀ A, ∃ Y Z, A = y Y + Q.embedding Z)
    (ha₂ : ∀ Y Z, y Y = Q.embedding Z → ∃ A, z Y = M.embedding A ∧
      ν (z Y) + halfTrace z Y = 0 ∧ ∀ f, M.group.tangent A (ψ f) = Q.group.tangent Z f)
    (hc₂ : ∀ k Y, ∃ W, y W = Q.adjoint (n k) (y Y) ∧ z W = M.adjoint k (z Y) ∧
      ν (z W) + halfTrace z W = ν (z Y) + halfTrace z Y) :
    ∃ T : Representation.Equiv (V₀).obj.ρ (I).obj.ρ, ∀ v, q₀ (T v) = q₂ (q₁ v) := by
  have h₁ := compact_values P i j r η (U₀).compact (U₀).differential
    (U₀).compatible φ hi hs₁ ha₁ hc₁
  have h₂ := compact_values Q n y z ν τ d h ψ hn hs₂ ha₂ hc₂
  obtain ⟨a, ha, _⟩ := induction_stages P i n j y c s r z η ν μ τ d (U₀).differential
    hc e he hs hr hμ hg Q.group (regular_restriction i φ hi) (V₀).compatible q₁ q₂
    (compact_evaluation_lie P i j r η (U₀).compact (U₀).differential)
    (compact_evaluation_lie Q n y z ν τ d)
    (compact_evaluation_separates P i j r η (U₀).compact (U₀).differential hs₁)
    (compact_evaluation_separates Q n y z ν τ d hs₂) h₁ h₂
  let T : Representation.Equiv (V₀).obj.ρ (I).obj.ρ :=
    Representation.Equiv.mk a.toLinearEquiv (fun w ↦ by
      rw [← GK.joint_eq (V₀)]
      exact a.isIntertwining' w)
  exact ⟨T, ha⟩

end Langlands.HarishChandra.Parabolic

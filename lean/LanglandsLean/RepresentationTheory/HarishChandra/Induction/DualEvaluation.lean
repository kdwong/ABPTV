import LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedInduction
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.Contragredient
import Mathlib.Tactic.Ring

/-! # Evaluation on the dual inducing data -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra


namespace Langlands.HarishChandra.PairInduction

attribute [local instance] additive

variable {K g B V E : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Monoid B]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  (P : HarishChandraPair K g) (j : B →* FreeMonoid (K ⊕ g)) (τ : Representation ℂ B E)
  {π : Representation ℂ (FreeMonoid (K ⊕ g)) V}

/-- The Frobenius lift is injective exactly when all translates of
the parabolic map separate the source.

Blueprint: harish_chandra.dual_evaluation
-/
theorem injective_lift_iff (hπ : ∀ v, Relations P π v)
    (a : Representation.IntertwiningMap (π.comp j) τ) :
    Function.Injective (lift P j τ hπ a) ↔ ∀ v, (∀ w, a (π w v) = 0) → v = 0 := by
  constructor
  · intro hi v hv
    apply hi
    rw [map_zero]
    exact Subtype.ext (Subtype.ext (funext hv))
  intro hs x y h
  apply sub_eq_zero.mp
  apply hs
  intro w
  have he := congrArg (fun f ↦ (evaluation P j τ) ((space P j τ).toRepresentation w f)) h
  simp only [← Representation.IntertwiningMap.isIntertwining, evaluation_lift] at he
  rw [map_sub, map_sub, sub_eq_zero]
  exact he

end Langlands.HarishChandra.PairInduction

namespace Langlands.HarishChandra.Parabolic

open PairInduction

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K p q l g V E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} (h : IsGKModule P ρ σ)
  (i : H →* K) (j' : q →ₗ⁅ℂ⁆ g) (r' : q →ₗ⁅ℂ⁆ l) (ν : LieCharacter ℂ l)
  {Q : HarishChandraPair H l} {τ : Representation ℂ H E}
  {d : l →ₗ⁅ℂ⁆ Module.End ℂ E} (hτ : IsGKModule Q τ d)

/-- The infinitesimal character of the inverse one-dimensional twist.

Blueprint: harish_chandra.dual_evaluation
-/
def dualCharacter : LieCharacter ℂ l :=
  ⟨-ν.toLinearMap, fun {X Y} ↦ by
    change -ν ⁅X, Y⁆ = ⁅-ν X, -ν Y⁆
    rw [lieCharacter_apply_lie, neg_zero, Ring.lie_def, mul_comm, sub_self]⟩

set_option quotPrecheck false
open Representation (IntertwiningMap)

local notation "F" => (finitePart ρ.dual).toSubmodule
local notation "X'" => (joint (dual ρ) (dualLie h))

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable (δ : IntertwiningMap
  ((joint (dual ρ) (dualLie h)).comp (inclusion i j'))
  (joint (dual τ) (action r' (dualCharacter ν) (dualLie hτ))))

/-- Evaluation at the identity on the induced realization of the
contragredient, followed by the inclusion of the finite dual in the full dual.

Blueprint: harish_chandra.dual_evaluation
-/
def dualEvaluation : F →ₗ[ℂ] Module.Dual ℂ E :=
  (finitePart τ.dual).toSubmodule.subtype.comp δ.toLinearMap

local notation "e" => (dualEvaluation h i j' r' ν hτ δ)
set_option maxHeartbeats 900000 in
/-- Injectivity of the dual realization suffices for separation by translates.

Blueprint: harish_chandra.dual_evaluation
-/
theorem dualEvaluation_separates (hδ : ∀ f, (∀ w, δ (X' w f) = 0) → f = 0) (f : F)
    (hf : ∀ w, e (X' w f) = 0) : f = 0 := by
  exact hδ f fun w ↦ Subtype.ext (hf w)

/-- Transposition of the compact Levi action under evaluation.

Blueprint: harish_chandra.dual_evaluation
-/
theorem dualEvaluation_group (k : H) (f : F) (x : E) :
    e (dual ρ (i k)⁻¹ f) x = e f (τ k x) := by
  have hk : δ (dual ρ (i k⁻¹) f) = dual τ k⁻¹ (δ f) :=
    δ.isIntertwining _ _ (FreeMonoid.of (.inl k⁻¹)) f
  rw [map_inv] at hk
  change (δ (dual ρ (i k)⁻¹ f)).val x = (δ f).val (τ k x)
  rw [hk]
  change (δ f).val (τ (k⁻¹)⁻¹ x) = _
  rw [inv_inv]

set_option maxHeartbeats 900000 in
/-- The negative of the transpose has twist ν + ρ for the opposite
parabolic because the two half traces have opposite signs on the Levi.

Blueprint: harish_chandra.dual_evaluation
-/
theorem dualEvaluation_lie (j : p →ₗ⁅ℂ⁆ g) (r : p →ₗ⁅ℂ⁆ l)
    (t : l →ₗ⁅ℂ⁆ p) (t' : l →ₗ⁅ℂ⁆ q)
    (ht : ∀ Z, r (t Z) = Z) (ht' : ∀ Z, r' (t' Z) = Z)
    (hj : ∀ Z, j (t Z) = j' (t' Z)) (hr : ∀ Z, halfTrace r' (t' Z) = -halfTrace r (t Z))
    (Z : l) (f : F) (x : E) :
    e (-(dualLie h (j (t Z)) f)) x = e f (action r ν d (t Z) x) := by
  have hl : δ (dualLie h (j' (t' Z)) f) = action r' (dualCharacter ν) (dualLie hτ) (t' Z) (δ f) :=
    δ.isIntertwining _ _ (FreeMonoid.of (.inr (t' Z))) f
  rw [hj]
  change (δ (-(dualLie h (j' (t' Z)) f))).val x = (δ f).val (action r ν d (t Z) x)
  rw [map_neg, hl]
  change -(-(δ f).val (d (r' (t' Z)) x) +
    (-ν (r' (t' Z)) + halfTrace r' (t' Z)) * (δ f).val x) =
      (δ f).val (d (r (t Z)) x + (ν (r (t Z)) + halfTrace r (t Z)) • x)
  rw [ht, ht', hr, map_add, map_smul, smul_eq_mul]
  ring

end Langlands.HarishChandra.Parabolic

import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.InductionCompactEquiv
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactCompatibility

/-! # Compact values of normalized induction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

open PairInduction

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

variable {K H g p l E : Type*} [Group K] [Group H]
  [LieRing g] [LieAlgebra ℂ g] [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l]
  [AddCommGroup E] [Module ℂ E] (P : HarishChandraPair K g) (i : H →* K)
  (j : p →ₗ⁅ℂ⁆ g) (r : p →ₗ⁅ℂ⁆ l) (ν : LieCharacter ℂ l)
  (η : Representation ℂ H E) (d : l →ₗ⁅ℂ⁆ Module.End ℂ E)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

local notation "I" => (induction r ν η d P i j)
local notation "M₀" => (joint η (action r ν d))
local notation "J" => (inclusion i j)

/-- Evaluation viewed as a morphism for the compact Levi action.

Blueprint: harish_chandra.compact_values
-/
def compact_evaluation : IntertwiningMap ((I).compact.comp i) η where
  toLinearMap := (evaluation P J M₀).toLinearMap
  isIntertwining' k := LinearMap.ext fun v ↦
    (evaluation P J M₀).isIntertwining _ _ (FreeMonoid.of (.inl k)) v

local notation "ev" => (compact_evaluation P i j r ν η d)

/-- The same evaluation intertwines the normalized parabolic action.

Blueprint: harish_chandra.compact_values
-/
theorem compact_evaluation_lie (A : p) (v : (I).obj) :
    ev ((I).differential (j A) v) = action r ν d A (ev v) :=
  (evaluation P J M₀).isIntertwining _ _ (FreeMonoid.of (.inr A)) v

/-- Separation by compact translates alone.

Blueprint: harish_chandra.compact_values
-/
theorem compact_evaluation_separates (hs : ∀ A, ∃ Y Z, A = j Y + P.embedding Z)
    (v : (I).obj) (hv : ∀ k, ev ((I).compact k v) = 0) : v = 0 := by
  refine compact_separation (I).compatible j hs (ev).toLinearMap ?_ ?_ v hv
  · intro Y x hx
    change ev ((I).differential (j Y) x) = 0
    rw [compact_evaluation_lie, show ev x = 0 from hx, map_zero]
  · intro x hx
    rw [GK.joint_eq] at hx
    exact eq_zero_of_evaluation P J M₀ x hx

/-- All regular compact values occur under the differential and conjugation
compatibility conditions for the parabolic and its compact subgroup.

Blueprint: harish_chandra.compact_values
-/
theorem compact_values {M : HarishChandraPair H l} (h : IsGKModule M η d)
    (φ : P.group.Coord →ₐ[ℂ] M.group.Coord)
    (hi : ∀ k a, M.group.point k (φ a) = P.group.point (i k) a)
    (hs : ∀ A, ∃ Y Z, A = j Y + P.embedding Z)
    (ha : ∀ Y Z, j Y = P.embedding Z → ∃ A, r Y = M.embedding A ∧
      ν (r Y) + halfTrace r Y = 0 ∧ ∀ f, M.group.tangent A (φ f) = P.group.tangent Z f)
    (hc : ∀ k Y, ∃ W, j W = P.adjoint (i k) (j Y) ∧ r W = M.adjoint k (r Y) ∧
      ν (r W) + halfTrace r W = ν (r Y) + halfTrace r Y)
    (f : K → E) (hf : IsCompactSection P.group i η f) :
    ∃ v : (I).obj, ∀ k, ev ((I).compact k v) = f k := by
  refine full_compact_restriction P i j r ν η d hs ?_ ?_ f hf
  · intro Y Z hYZ
    obtain ⟨A, hr, hz, ht⟩ := ha Y Z hYZ
    exact normalized_agreement i h r ν φ hi (CompactInduction.rational P.group i η)
      (CompactInduction.evaluation P.group i η) Y Z A hr hz ht
  · intro k Y
    obtain ⟨W, hw, hr, hz⟩ := hc k Y
    exact ⟨W, hw, normalized_covariance h r ν k Y W hr hz⟩

end Langlands.HarishChandra.Parabolic

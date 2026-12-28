import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.CompactDifferential
import Mathlib.Tactic.Abel

/-! # Verification of the Lie bracket by parabolic evaluation -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K p g V E : Type*} [Group K] [LieRing p] [LieAlgebra ℂ p]
  [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module ℂ E] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V}

/-- The bracket is determined by the compact group action, its differential
and the action of the parabolic on evaluation at the identity.

Blueprint: harish_chandra.bracket_evaluation
-/
theorem bracket_of_evaluation (h : P.group.IsRational ρ)
    (j : p →ₗ⁅ℂ⁆ g) (hs : ∀ X, ∃ Y Z, X = j Y + P.embedding Z)
    (d : p →ₗ⁅ℂ⁆ Module.End ℂ E) (q : V →ₗ[ℂ] E)
    (hq : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0)
    (L : g →ₗ[ℂ] Module.End ℂ V)
    (hc : ∀ k X v, ρ k (L X v) = L (P.adjoint k X) (ρ k v))
    (hk : ∀ Z, L (P.embedding Z) = compactDifferential h Z)
    (hp : ∀ Y v, q (L (j Y) v) = d Y (q v)) (A B : g) :
    L ⁅A,B⁆ = ⁅L A,L B⁆ := by
  have left (Z : P.group.Lie) (Y : g) (v : V) :
      q (L ⁅P.embedding Z,Y⁆ v) =
        q (L (P.embedding Z) (L Y v)) - q (L Y (L (P.embedding Z) v)) := by
    rw [hk, differentiate_covariance h L hc, map_add, add_sub_cancel_right]
  have right (Y : g) (Z : P.group.Lie) (v : V) :
      q (L ⁅Y,P.embedding Z⁆ v) =
        q (L Y (L (P.embedding Z) v)) - q (L (P.embedding Z) (L Y v)) := by
    rw [← lie_skew, map_neg, LinearMap.neg_apply, map_neg, left, neg_sub]
  have par (X Y : p) (v : V) :
      q (L ⁅j X,j Y⁆ v) = q (L (j X) (L (j Y) v)) - q (L (j Y) (L (j X) v)) := by
    rw [← j.map_lie]
    simp only [hp, d.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply]
  have ev (X Y : g) (v : V) :
      q (L ⁅X,Y⁆ v) = q (L X (L Y v)) - q (L Y (L X v)) := by
    obtain ⟨x, u, rfl⟩ := hs X
    obtain ⟨y, w, rfl⟩ := hs Y
    simp only [add_lie, lie_add, map_add, LinearMap.add_apply, left, right, par]
    abel
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply hq
  intro k
  change q (ρ k (L ⁅A,B⁆ v - (L A (L B v) - L B (L A v)))) = 0
  simp only [map_sub, hc, P.map_lie, ev, sub_self]

end Langlands.HarishChandra

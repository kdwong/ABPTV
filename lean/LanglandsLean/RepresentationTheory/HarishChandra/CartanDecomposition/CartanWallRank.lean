import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallDirection
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedKilling

/-! # The derived rank and compact orthogonality in a wall Levi -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K C g m Ω : Type*} [Group K] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
  [AddCommGroup Ω] [Module ℂ Ω]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m}
  {e : PairEmbedding M P} {A : Ω →ₗ[ℂ] m}

variable {H l : Type*} [Group H] [LieRing l] [LieAlgebra ℂ l]
  {Q : HarishChandraPair H l} {e₀ : PairEmbedding M P}
  {j : PairEmbedding Q P} {n : PairEmbedding M Q} {α : Dual ℂ Ω}

variable (θ : l ≃ₗ⁅ℂ⁆ l) (hθ : ∀ U, θ (Q.embedding U) = Q.embedding U)
include hθ

set_option maxHeartbeats 1200000 in
/-- The derived part of the fixed Levi has only one additional direction.

Blueprint: harish_chandra.cartan_wall_rank
-/
theorem cartan_wall_rank [HasCentralRadical ℂ l] {b : m}
    (ha : ∀ z, θ (n.b (A z)) = -n.b (A z))
    (hs : ∀ X : m, ∃ Y ∈ derivedSeries ℂ m 1, ∃ Z z, X = Y + M.embedding Z + A z)
    (hd : n.b b ∈ derivedSeries ℂ l 1)
    (ht : ∀ z (Y : l), ⁅n.b (A z) - α z • n.b b,Y⁆ = 0)
    (X : m) (hX : n.b X ∈ derivedSeries ℂ l 1) :
    ∃ Y ∈ derivedSeries ℂ m 1, ∃ (Z : M.group.Lie) (c : ℂ), X = Y + M.embedding Z + c • b := by
  have := Q.finite
  obtain ⟨Y,hY,Z,z,rfl⟩ := hs X
  have hy : n.b Y ∈ derivedSeries ℂ l 1 :=
    LieIdeal.derivedSeries_map_le (f := n.b) 1 (LieIdeal.mem_map hY)
  rw [add_assoc,map_add,map_add,← n.compatible] at hX
  have h₁ := (derivedSeries ℂ l 1).sub_mem hX hy
  rw [add_sub_cancel_left] at h₁
  have h₂ : θ (Q.embedding (n.di Z) + n.b (A z)) ∈ derivedSeries ℂ l 1 :=
    LieIdeal.derivedSeries_map_le (f := θ.toLieHom) 1 (LieIdeal.mem_map h₁)
  rw [map_add,hθ,ha] at h₂
  have he : n.b (A z) ∈ derivedSeries ℂ l 1 := by
    have h := (derivedSeries ℂ l 1).sub_mem h₁ h₂
    rw [add_sub_add_left_eq_sub,sub_neg_eq_add,← two_smul ℂ] at h
    have hh := (derivedSeries ℂ l 1).smul_mem ((2 : ℂ)⁻¹) h
    rw [smul_smul,inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0),one_smul] at hh
    exact hh
  have hc : n.b (A z) - α z • n.b b ∈ center ℂ l := by
    intro T
    rw [← lie_skew,ht,neg_zero]
  have hz : n.b (A z) - α z • n.b b ∈ center ℂ l ⊓ derivedSeries ℂ l 1 :=
    ⟨hc,(derivedSeries ℂ l 1).sub_mem he ((derivedSeries ℂ l 1).smul_mem _ hd)⟩
  rw [TauCeti.center_inf_derivedSeries_eq_bot ℂ l,LieSubmodule.mem_bot,sub_eq_zero,
    ← map_smul] at hz
  exact ⟨Y,hY,Z,α z,by rw [n.faithful hz]⟩

/-- The opposite eigenspaces are orthogonal for the Killing form.

Blueprint: harish_chandra.cartan_wall_rank
-/
theorem cartan_wall_compact {d : l} (hd : θ d = -d) (U : Q.group.Lie) :
    killingForm ℂ l d (Q.embedding U) = 0 := by
  have := Q.finite
  have hh := killingForm_of_equiv_apply θ d (Q.embedding U)
  rw [hd,hθ,map_neg,LinearMap.neg_apply] at hh
  exact neg_eq_self.mp hh

end Langlands.HarishChandra.Parabolic

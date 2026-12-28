import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallDirection
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedKilling

/-! # Compact action on the central part of a split family -/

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

theorem central_compact (k : H) (X : l) (hx : X ∈ center ℂ l) :
    Q.adjoint k X ∈ center ℂ l := by
  intro Y
  have hh := congrArg (Q.adjoint k) (show ⁅Q.adjoint k⁻¹ Y,X⁆ = 0 from hx _)
  rwa [Q.map_lie,← End.mul_apply,← map_mul,mul_inv_cancel,map_one,
    End.one_apply,map_zero] at hh

/-- Trivial action on the abelianization implies the required wall fixation.

Blueprint: harish_chandra.wall_pointwise
-/
theorem WallDirection.fixed_of_abelianization [HasCentralRadical ℂ l]
    (W : WallDirection j n A α)
    (hK : ∀ k X, Q.adjoint k X - X ∈ derivedSeries ℂ l 1) (k : H) (z : Ω) :
    Q.adjoint k (n.b (A z) - α z • n.b W.b) = n.b (A z) - α z • n.b W.b := by
  have := Q.finite
  let X := n.b (A z) - α z • n.b W.b
  have hx : X ∈ center ℂ l := by
    intro Y
    rw [← lie_skew,show ⁅X,Y⁆ = 0 from W.transverse z Y,neg_zero]
  have hd : Q.adjoint k X - X ∈ center ℂ l ⊓ derivedSeries ℂ l 1 :=
    ⟨(center ℂ l).sub_mem (central_compact (Q := Q) k X hx) hx,hK k X⟩
  rw [TauCeti.center_inf_derivedSeries_eq_bot ℂ l,LieSubmodule.mem_bot,sub_eq_zero] at hd
  exact hd

end Langlands.HarishChandra.Parabolic

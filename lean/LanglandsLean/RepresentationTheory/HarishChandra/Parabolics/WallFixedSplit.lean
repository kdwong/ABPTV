import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallLevi
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedKilling

/-! # The larger compact Levi fixes the split wall pointwise -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

variable {Ω K C g p q m : Type*} [Group K] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] [LieRing m] [LieAlgebra ℂ m]
  [AddCommGroup Ω] [Module ℂ Ω]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m} {e₀ : PairEmbedding M P}
  {U : Splitting e₀ p} {U' : Splitting e₀ q} {D : Ω →ₗ[ℂ] m} {α : Module.Dual ℂ Ω}

universe u

attribute [local instance] WallLevi.grp WallLevi.ring WallLevi.alg

set_option maxHeartbeats 1600000 in
/-- Compact conjugation fixes the central split family on the wall.

Blueprint: harish_chandra.wall_fixed_split
-/
theorem WallLevi.fixed_wall (F : WallLevi.{u} U U' D α)
    (k : K) (hk : k ∈ Set.range F.e.i) (z : Ω) (hz : α z = 0) :
    P.adjoint k (e₀.b (D z)) = e₀.b (D z) := by
  rcases F with @⟨H,grp,l,ring,alg,red,Q,compactRed,e,n,a,ar,aa,A,b,br,ba,B,b',br',ba',
    B',he,hi,hi',W,ho,hs,hK,hθ⟩
  have := Q.finite
  obtain ⟨h,rfl⟩ := hk
  have hc (Y : l) : ⁅n.b (D z),Y⁆ = 0 := by
    have hh := W.transverse z Y
    rwa [hz,zero_smul,sub_zero] at hh
  have hc' : Q.adjoint h (n.b (D z)) - n.b (D z) ∈ center ℂ l := by
    intro X
    rw [← lie_skew,sub_lie,hc,sub_zero]
    have hh := congrArg (Q.adjoint h) (hc (Q.adjoint h⁻¹ X))
    rw [Q.map_lie,← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,
      Module.End.one_apply,map_zero] at hh
    rw [hh,neg_zero]
  have hd : Q.adjoint h (n.b (D z)) - n.b (D z) ∈ center ℂ l ⊓ derivedSeries ℂ l 1 :=
    ⟨hc',hK h _⟩
  rw [TauCeti.center_inf_derivedSeries_eq_bot ℂ l,LieSubmodule.mem_bot,sub_eq_zero] at hd
  change P.adjoint (e.i h) (e₀.b (D z)) = _
  rw [he,e.equivariant,hd]

end Langlands.HarishChandra.Parabolic

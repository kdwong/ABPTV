import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.AdjointDensity
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberCentre
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberStabilizer
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.SplitOrthogonality
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SplitFaceMaximum

/-! # Invariance under the full compact Levi -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

variable (C : CartanChamber.{w₀} b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {I : Type*} [Fintype I] {Z : I → P.group.Lie}
  [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  [HasCentralRadical ℂ g] {S : SplitCartan P b Z}
  {N' M' : Set g} {D : Type*} {r : D → H}

set_option maxHeartbeats 2900000 in
/-- The full compact Levi fixes the split centre, including in the disconnected case.

Blueprint: unitary_shimura.split_levi_fixed
-/
theorem CartanChamber.fixed (hf : ∀ h, Q.adjoint h a = a) (hc : ∀ U : l, ⁅a,U⁆ = 0)
    (B : RestrictedIwasawa S N' M') (hs : ∀ y, S.A y = -e.b (C.H₀ (y,0)))
    (hd : ∀ f : Q.group.Coord, (∀ k, Q.group.point (r k) f = 0) → f = 0)
    (hk : ∀ k, ∃ l, S.compact.a l = e.i (r k))
    {y : Dual ℝ X} (hy : ∀ i ∈ J, y (R.root i) = 0) (h : H) :
    Q.adjoint h (C.H₀ (y,0)) = C.H₀ (y,0) := by
  have := P.finite
  refine fixed_of_dense Q.rational hd _ (fun k ↦ ?_) h
  obtain ⟨k₀,hl⟩ := hk k
  have hx : P.adjoint (S.compact.a k₀⁻¹)⁻¹ (S.A C.x) = S.A C.x := by
    rw [map_inv S.compact.a,inv_inv,hl,hs,C.h₀,map_neg,e.equivariant,hf]
  have hm := S.face_maximum C.hx hy k₀⁻¹ hx
  rw [map_inv S.compact.a,inv_inv] at hm
  let V := P.adjoint (S.compact.a k₀) (S.A y) - S.A y
  have hp : V ∈ S.p :=
    S.p.sub_mem (S.stable k₀ _ (S.sub (S.split y))) (S.sub (S.split y))
  have hz : S.A y = -C.j (C.Z (y,0)) := by rw [hs,C.hZ]
  have hu : V ∈ derivedSeries ℂ g 1 := by
    obtain ⟨u,_,he⟩ := C.inner (S.compact.a k₀)
    unfold V
    rw [hz,map_neg,he]
    exact sub_mem (neg_mem (Osborne.semisimple_image C.j _))
      (neg_mem (Osborne.semisimple_image C.j _))
  have h₀ (v : l) : ⁅Q.adjoint (r k) (C.H₀ (y,0)),v⁆ = 0 := by
    have hh := congrArg (Q.adjoint (r k)) (C.central hc hy (Q.adjoint (r k)⁻¹ v))
    rwa [Q.map_lie,← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,
      Module.End.one_apply,map_zero] at hh
  have he : V = 0 := by
    refine B.separates hp hu ?_ hm
    intro x
    unfold V
    rw [sub_lie,S.abelian _ (S.split y) _ (S.split x),sub_zero,hs,hs,hl,
      map_neg,e.equivariant,neg_lie,lie_neg,neg_neg,← e.b.map_lie,h₀,map_zero]
  apply e.faithful
  unfold V at he
  rw [sub_eq_zero,hl,hs,map_neg,e.equivariant,neg_inj] at he
  exact he

end Langlands.RealCoveringGroups.StandardIntegral

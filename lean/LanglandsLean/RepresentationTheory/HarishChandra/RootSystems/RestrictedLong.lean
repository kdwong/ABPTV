import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.FrameLong
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberStabilizer
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedBoundary
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.IntrinsicImage

/-! # The intrinsic Langlands quotient of an algebraic standard module -/

noncomputable section

open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ w₁ v κ γ ε

variable {ι : Type} {X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  {b : R.Base} {J : Set ι} [Fintype J]
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}


variable {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}
  {E : Type v} [AddCommGroup E] [Module ℂ E]
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  [(joint τ d).IsIrreducible]

attribute [local instance] PairInduction.additive CompactInduction.additive

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable {p' u' : Type*} [LieRing p'] [LieAlgebra ℂ p'] [LieRing u'] [LieAlgebra ℂ u']
  [Module.Finite ℂ u'] [LieModule.IsNilpotent u' u']
  {B : Splitting e p'} {i' : u' →ₗ⁅ℂ⁆ g} {M : Set l} {ξ ρM : X}
  (ν : LieCharacter ℂ l) (hτ : IsGKModule Q τ d)

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "O" => (induction B.r ν τ d P e.i B.j)

variable {J₀ : Type} [Fintype J₀] {Z : J₀ → P.group.Lie}

set_option maxHeartbeats 7000000 in
/-- All nonzero opposite operators realize the canonical irreducible head.

Blueprint: unitary_shimura.restricted_long
-/
theorem restricted_long
    (ho : Opposite A B a)
    (hs : ∀ k, P.adjoint k (e.b a) = e.b a → ∃ h, k = e.i h)
    (hν : ∀ k X, ν (Q.adjoint k X) = ν X) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (ha : Q.group.FiniteMultiplicities τ)
    (C : CartanChamber.{w₀} b J A a i N)
    (F : CartanChamber.{w₁} b J B (-a) i' M)
    (hξ : IsParabolicallyPositive R b J (R.toLinearMap ξ))
    (hd : ∀ y : Dual ℝ X, (-ν (C.H₀ (y,0)) + halfTrace A.r (A.t (C.H₀ (y,0))) -
      C.r (y,0)).re = -y ξ - y ρM)
    (hd' : ∀ y : Dual ℝ X, (ν (F.H₀ (y,0)) + halfTrace B.r (B.t (F.H₀ (y,0))) -
      F.r (y,0)).re = -y ξ - y ρM)
    (ht : HasTemperedExponents R J ρM (fun y ↦ dualLie hτ (C.H₀ (y,0))) (dualLie hτ '' N))
    (ht' : HasTemperedExponents R J ρM (fun y ↦ d (F.H₀ (y,0))) (d '' M))
    {negRoots posRoots : Set g} {S : SplitCartan P b Z}
    (D : RestrictedIwasawa S negRoots posRoots) (he : S.A F.x = -e.b a)
    (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ posRoots)
    (hi' : Submodule.span ℂ (Set.range i') = Submodule.span ℂ negRoots) :
    harishChandra P I ∧ harishChandra P O ∧
    harishChandra P (I).head ∧ harishChandra P (GK.submodule (X := O) (O).socle) ∧
    IsMonoform (O).obj.ρ ∧
    (∀ U : Subrepresentation (I).obj.ρ, U ≠ ⊤ →
      ∀ f : IntertwiningMap U.toRepresentation (O).obj.ρ, f = 0) ∧
    (∃ T : IntertwiningMap (I).obj.ρ (O).obj.ρ, T ≠ 0) ∧
    ∀ T : IntertwiningMap (I).obj.ρ (O).obj.ρ, T ≠ 0 →
      T.ker _ _ = (I).radical ∧ T.range _ _ = (O).socle ∧
      (I).head.obj.ρ.IsIrreducible ∧ (O).socle.toRepresentation.IsIrreducible ∧
      (∃! α : Representation.Equiv (I).head.obj.ρ (O).socle.toRepresentation,
        ∀ v, (α ((GK.projection (X := I) (I).radical).hom.hom v)).val = T v) ∧
      ∀ f : IntertwiningMap (I).obj.ρ (O).obj.ρ, ∃! c : ℂ, f = c • T := by
  obtain ⟨hk,hl,hθ⟩ := C.grading_properties S he hs
  obtain ⟨ψ,_,L,_⟩ := ho.exists_grading_line ν hν hν₀ hk hl hθ
  obtain ⟨b₀,hm,hn,hF⟩ := D.boundary F.hx he hi
  obtain ⟨hV,_,hO,hv⟩ := frame_vanishing ν hτ ho L hν hν₀ ha C F hξ hd hd' ht ht'
    hm hn hi hi' hF
  have h₁ : harishChandra P I :=
    ⟨(I).compact,(I).differential,hV,(GK.joint_eq _).symm⟩
  have h₂ : harishChandra P O :=
    ⟨(O).compact,(O).differential,F.induced hτ ha ν hν hν₀,(GK.joint_eq _).symm⟩
  have hT := opposite_induction A B ν hτ ho hν hν₀ ha hk hl hθ hV.2.2
  rw [GK.joint_eq] at hv hT
  exact ⟨h₁,h₂,(I).harish_chandra_head h₁,(O).harish_chandra_submodule h₂ _,hO,hv,hT,
    (I).intrinsic_image O h₂ hO hv⟩

end Langlands.RealCoveringGroups.StandardIntegral

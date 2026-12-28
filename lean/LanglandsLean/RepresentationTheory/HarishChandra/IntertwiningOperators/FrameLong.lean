import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ChamberInduction
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FrameExponents
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.LeadingVanishing
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.MonoformLong
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ComparisonInduction

/-! # The Langlands image without a dualizing automorphism -/

noncomputable section

open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ w₁ w₂ v κ γ ε

variable {ι X Y : Type*} [Fintype ι]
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
local notation "D₊" => (induction A.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i A.j)
local notation "X₊" => (joint (I).compact (I).differential)

set_option maxHeartbeats 7000000 in
/-- Vanishing of all proper submodule maps into the opposite induction.

Blueprint: unitary_shimura.frame_long
-/
theorem frame_vanishing
    (ho : Opposite A B a) {ψ : ℂ → LieCharacter ℂ l} (L : IsGradingLine e a ψ)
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
    {negRoots posRoots : Set g} {b₀ : g}
    (hm : PositivePerturbation negRoots (-(e.b a)) (-b₀)) (hn : PositivePerturbation posRoots (e.b a) b₀)
    (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ posRoots)
    (hi' : Submodule.span ℂ (Set.range i') = Submodule.span ℂ negRoots)
    (hF : ∀ t : ℝ, 0 < t → Nonempty (OppositeFrame.{w₂} P negRoots i (-(e.b a) + (t : ℂ) • (-b₀)))) :
    IsHarishChandraModule P (I).compact (I).differential ∧
    IsHarishChandraModule P (D₊).compact (D₊).differential ∧
    IsMonoform (O).obj.ρ ∧
    ∀ W : Subrepresentation X₊, W ≠ ⊤ →
      ∀ U : IntertwiningMap W.toRepresentation (O).obj.ρ, U = 0 := by
  have := P.finite
  obtain ⟨ω,hω⟩ := central_scalar hτ ha ho.fixed ho.central
  have hω₁ (v : E) : d (-a) v = (-ω) • v := by
    rw [map_neg,LinearMap.neg_apply,hω,neg_smul]
  have hk (Z) : killingForm ℂ g (e.b (-a)) (P.embedding Z) = 0 := by
    rw [map_neg,map_neg,LinearMap.neg_apply,L.compact,neg_zero]
  have hs (k) (he : ∀ X, killingForm ℂ g (e.b (-a)) (P.adjoint k X) =
      killingForm ℂ g (e.b (-a)) X) : ∃ h, k = e.i h := by
    apply L.stabilizer
    simpa only [map_neg,LinearMap.neg_apply,neg_inj] using he
  obtain ⟨_,_,L',_⟩ := ho.symm.exists_grading_line ν hν hν₀ hk hs L.symmetric
  have hO := (F.negative ho.symm L' hτ ha ν hν hν₀ hω₁ hξ hd' ht').1
  have hV := C.induced hτ ha ν hν hν₀
  have := dual_irreducible hτ ha
  have hA := dual_admissible Q.reductive hτ.1 ha
  have h₁ (k Y) : dualCharacter ν (Q.adjoint k Y) = dualCharacter ν Y :=
    congrArg Neg.neg (hν k Y)
  have h₂ (U) : dualCharacter ν (Q.embedding U) = 0 := (congrArg Neg.neg (hν₀ U)).trans neg_zero
  have hω₂ (f : (finitePart τ.dual).toSubmodule) : dualLie hτ a f = (-ω) • f := by
    refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
    change -f.val (d a x) = -ω * f.val x
    rw [hω,map_smul,smul_eq_mul,neg_mul]
  have hD := C.induced (contragredient hτ) hA (dualCharacter ν) h₁ h₂
  have hb := (C.negative ho L (contragredient hτ) hA (dualCharacter ν) h₁ h₂ hω₂ hξ hd ht).2
  have hχ : dualCharacter ν a + halfTrace A.r (A.t a) + -ω =
      halfTrace A.r (A.t a) - ν a - ω := by
    change -ν a + _ + _ = _
    abel
  rw [hχ] at hb
  obtain ⟨φ⟩ := A.dual_equiv ν hτ hν hν₀ ha
  have hg : IsFinitelyGeneratedLieAction ((dualLie (I).compatible).comp i) :=
    lie_generation_of_embedding (C.hI.good hD).finite φ.symm.toLinearMap φ.symm.injective
      fun X v ↦ φ.symm.toIntertwiningMap.isIntertwining _ _ (FreeMonoid.of (.inr (i X))) v
  have he := opposite_exponents_of_frames hm hn hi hF hi' (F.generators_span.symm.trans hi')
    (C.hi.symm.trans hi) (I).compatible (F.hI.good hV).finite hg
  have hu := F.ordinary_nonzero hτ ha
  rw [← power_span d F.levi_span] at hu
  have hv := leading_vanishing A B ν hτ ho hν hν₀ ha hω (F.S₁ : Set l) _
    F.levi_generators hu hb (he _)
  exact ⟨hV,hD,hO,hv⟩

set_option maxHeartbeats 7000000 in
/-- The long image for arbitrary inducing modules satisfying the
two ordinary tempered inequalities.

Blueprint: unitary_shimura.frame_long
-/
theorem frame_long
    (ho : Opposite A B a) {ψ : ℂ → LieCharacter ℂ l} (L : IsGradingLine e a ψ)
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
    {negRoots posRoots : Set g} {b₀ : g}
    (hm : PositivePerturbation negRoots (-(e.b a)) (-b₀)) (hn : PositivePerturbation posRoots (e.b a) b₀)
    (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ posRoots)
    (hi' : Submodule.span ℂ (Set.range i') = Submodule.span ℂ negRoots)
    (hF : ∀ t : ℝ, 0 < t → Nonempty (OppositeFrame.{w₂} P negRoots i (-(e.b a) + (t : ℂ) • (-b₀)))) :
    IsHarishChandraModule P (I).compact (I).differential ∧
    IsHarishChandraModule P (D₊).compact (D₊).differential ∧
    ∃ T : IntertwiningMap X₊ (O).obj.ρ, T ≠ 0 ∧
      IsGreatest {U : Subrepresentation X₊ | U ≠ ⊤} (T.ker _ _) ∧
      IsLeast {U : Subrepresentation (O).obj.ρ | U ≠ ⊥} (T.range _ _) ∧
      ∀ U : IntertwiningMap X₊ (O).obj.ρ, ∃! c : ℂ, U = c • T := by
  obtain ⟨hV,hD,hO,hv⟩ := frame_vanishing ν hτ ho L hν hν₀ ha C F hξ hd hd' ht ht'
    hm hn hi hi' hF
  exact ⟨hV,hD,monoform_long A B ν hτ ho L hν hν₀ ha hV hv hO⟩

end Langlands.RealCoveringGroups.StandardIntegral

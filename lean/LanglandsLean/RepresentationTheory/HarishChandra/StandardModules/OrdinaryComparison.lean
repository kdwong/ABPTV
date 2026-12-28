import LanglandsLean.RepresentationTheory.HarishChandra.Duality.NonzeroContragredient
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.ProperMaps
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.OrdinaryVanishing
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ComparisonInduction
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualAdmissible

/-! # The long image via ordinary exponents -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

open Jacquet
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K p q l g E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  (A : Splitting e q) (B : Splitting e p)
  (ν : LieCharacter ℂ l) {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]
  {a : l} {ω : ℂ}

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "O" => (induction B.r ν τ d P e.i B.j)
local notation "D₊" => (induction A.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i A.j)
local notation "X₊" => (joint (I).compact (I).differential)
local notation "ε" => (compact_evaluation P e.i A.j A.r (dualCharacter ν) (dual τ) (dualLie hτ))
local notation "χ" => (halfTrace A.r (A.t a) - ν a - ω)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "D₋" => (induction B.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i B.j)
local notation "D₂" =>
  (induction B.r (dualCharacter (dualCharacter ν)) (dual (dual τ))
    (dualLie (contragredient hτ)) P e.i B.j)
local notation "ε₂" =>
  (compact_evaluation P e.i B.j B.r (dualCharacter (dualCharacter ν))
    (dual (dual τ)) (dualLie (contragredient hτ)))
local notation "χ₂" => (halfTrace B.r (B.t (-a)) - dualCharacter ν (-a) - ω)

set_option maxHeartbeats 3700000 in
/-- An arbitrary nonzero long map is determined up to scalar by
the ordinary exponent estimates and opposite exponent comparison.

Blueprint: harish_chandra.ordinary_comparison
-/
theorem ordinary_comparison (ho : Opposite A B a)
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (hb : ExcludesRay ((D₊).differential (e.b a)) ((D₊).differential '' A.positiveDirections a)
      χ (LinearMap.ker (ε).toLinearMap))
    (he : OppositeExponents (I).compatible (B.positiveDirections (-a))
      (A.positiveDirections a) (e.b a) χ)
    (hb₂ : ExcludesRay ((D₂).differential (e.b (-a)))
      ((D₂).differential '' B.positiveDirections (-a)) χ₂ (LinearMap.ker (ε₂).toLinearMap))
    (he₂ : OppositeExponents (D₋).compatible (A.positiveDirections (- -a))
      (B.positiveDirections (-a)) (e.b (-a)) χ₂)
    (T : IntertwiningMap X₊ (O).obj.ρ) (hn : T ≠ 0) :
    IsGreatest {C : Subrepresentation X₊ | C ≠ ⊤} (T.ker _ _) ∧
    IsLeast {C : Subrepresentation (O).obj.ρ | C ≠ ⊥} (T.range _ _) ∧
    ∀ U : IntertwiningMap X₊ (O).obj.ρ, ∃! c : ℂ, U = c • T := by
  obtain ⟨hk,_,hm⟩ := kernel_of_proper_vanishing
    (ordinary_vanishing A B ν hτ ho hν hν₀ had hω hb he) T hn
  have hn' : ∃ T' : IntertwiningMap (joint (D₋).compact (D₋).differential) (D₊).obj.ρ,
      T' ≠ 0 := by
    obtain ⟨α⟩ := A.dual_equiv ν hτ hν hν₀ had
    obtain ⟨β⟩ := B.dual_equiv ν hτ hν hν₀ had
    rw [GK.joint_eq]
    have hf : ∃ U : Hom (I).compact (I).differential (O).compact (O).differential, U ≠ 0 := by
      unfold Hom
      rw [GK.joint_eq O]
      exact ⟨T,hn⟩
    obtain ⟨U,hu⟩ := hf
    exact ⟨_,transport_nonzero β.symm α.symm one_ne_zero
      (Hom.contragredient_ne_zero (I).compatible (O).compatible U hu)⟩
  obtain ⟨T',ht'⟩ := hn'
  have := dual_irreducible hτ had
  have hd := dual_admissible Q.reductive hτ.1 had
  have hω' (f : (finitePart τ.dual).toSubmodule) : dualLie hτ (-a) f = ω • f := by
    refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
    change -f.val (d (-a) x) = ω * f.val x
    rw [map_neg, LinearMap.neg_apply, hω, map_neg, neg_neg, map_smul, smul_eq_mul]
  have hk' := (kernel_of_proper_vanishing
    (ordinary_vanishing B A (dualCharacter ν) (contragredient hτ)
      ho.symm (fun k Z ↦ congrArg Neg.neg (hν k Z))
      (fun Y ↦ (congrArg Neg.neg (hν₀ Y)).trans neg_zero) hd hω' hb₂ he₂) T' ht').1
  exact ⟨hk,compare_induction A B ν hτ hν hν₀ had T hk hm T' hk'⟩

end Langlands.HarishChandra.Parabolic

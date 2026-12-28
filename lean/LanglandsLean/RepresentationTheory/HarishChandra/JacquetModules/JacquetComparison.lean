import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetInduction
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualAdmissible

/-! # Uniqueness of the long map for algebraic normalized induction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

/-- Scalar uniqueness determines the image and the kernel of any
nonzero intertwiner.

Blueprint: harish_chandra.jacquet_comparison
-/
theorem equal_range_of_scalar {D V W : Type*} [Monoid D]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ D V} {τ : Representation ℂ D W}
    {T U : IntertwiningMap π τ} (hu : U ≠ 0) (h : ∃! c : ℂ, U = c • T) :
    U.ker _ _ = T.ker _ _ ∧ U.range _ _ = T.range _ _ := by
  obtain ⟨c, rfl, _⟩ := h
  have hc : c ≠ 0 := fun he ↦ hu (by rw [he, zero_smul])
  constructor
  · ext v
    change c • T v = 0 ↔ T v = 0
    rw [smul_eq_zero, or_iff_right hc]
  · ext w
    change (∃ v, c • T v = w) ↔ ∃ v, T v = w
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨c • v, map_smul T c v⟩
    · rintro ⟨v,rfl⟩
      exact ⟨c⁻¹ • v, by rw [map_smul, smul_inv_smul₀ hc]⟩

end Langlands.HarishChandra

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

set_option maxHeartbeats 2500000 in
/-- Apply the Jacquet argument on each side of the duality pairing.
This determines the entire morphism space, including at reducibility
parameters.

Blueprint: harish_chandra.jacquet_comparison
-/
theorem jacquet_comparison (ho : Opposite A B a)
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (hb : ExcludesRay ((D₊).differential (e.b a)) ((D₊).differential '' A.positiveDirections a)
      χ (LinearMap.ker (ε).toLinearMap))
    (hp : HasLeadingPairing (I).compatible e.i (A.positiveDirections a) (e.b a) χ)
    (hb₂ : ExcludesRay ((D₂).differential (e.b (-a)))
      ((D₂).differential '' B.positiveDirections (-a)) χ₂ (LinearMap.ker (ε₂).toLinearMap))
    (hp₂ : HasLeadingPairing (D₋).compatible e.i (B.positiveDirections (-a)) (e.b (-a)) χ₂) :
    ∃ T : IntertwiningMap X₊ (O).obj.ρ,
      IsGreatest {C : Subrepresentation X₊ | C ≠ ⊤} (T.ker _ _) ∧
      IsLeast {C : Subrepresentation (O).obj.ρ | C ≠ ⊥} (T.range _ _) ∧
      ∀ U : IntertwiningMap X₊ (O).obj.ρ, (∃! c : ℂ, U = c • T) ∧
        (U ≠ 0 → U.ker _ _ = T.ker _ _ ∧ U.range _ _ = T.range _ _ ∧
          (U.range _ _).toRepresentation.IsIrreducible) := by
  obtain ⟨T,_,_,hk,hI,hm,_⟩ := jacquet_induction.{_,_,_,_,_,_,_,0} A B ν hτ ho hν hν₀ had hω hb hp
  have := dual_irreducible hτ had
  have hd := dual_admissible Q.reductive hτ.1 had
  have hω' (f : (finitePart τ.dual).toSubmodule) : dualLie hτ (-a) f = ω • f := by
    refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
    change -f.val (d (-a) x) = ω * f.val x
    rw [map_neg, LinearMap.neg_apply, hω, map_neg, neg_neg, map_smul, smul_eq_mul]
  obtain ⟨T',_,_,hk',_⟩ := jacquet_induction.{_,_,_,_,_,_,_,0} B A (dualCharacter ν) (contragredient hτ)
    ho.symm (fun k Z ↦ congrArg Neg.neg (hν k Z))
    (fun Y ↦ (congrArg Neg.neg (hν₀ Y)).trans neg_zero) hd hω' hb₂ hp₂
  obtain ⟨hs,hs'⟩ := compare_induction A B ν hτ hν hν₀ had T hk hm T' hk'
  refine ⟨T,hk,hs,fun U ↦ ?_⟩
  have hu := hs' U
  refine ⟨hu, fun hn ↦ ?_⟩
  obtain ⟨hkU,he⟩ := equal_range_of_scalar hn hu
  exact ⟨hkU, he, he.symm ▸ hI⟩

end Langlands.HarishChandra.Parabolic

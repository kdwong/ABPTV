import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardValue
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.TransferLine

/-! # Regular long operators throughout the affine parameter space -/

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
  {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] [Module.Finite ℂ Ω] {x : Ω} {μ : Ω → LieCharacter ℂ l} {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]
  {a : l} {ω : ℂ}

set_option quotPrecheck false
local notation "I" => (induction A.r (μ x) τ d P e.i A.j)
local notation "O" => (induction B.r (μ x) τ d P e.i B.j)
local notation "D₊" => (induction A.r (dualCharacter (μ x)) (dual τ) (dualLie hτ) P e.i A.j)
local notation "X₊" => (joint (I).compact (I).differential)
local notation "ε" => (compact_evaluation P e.i A.j A.r (dualCharacter (μ x)) (dual τ) (dualLie hτ))
local notation "χ" => (halfTrace A.r (A.t a) - (μ x) a - ω)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "D₋" => (induction B.r (dualCharacter (μ x)) (dual τ) (dualLie hτ) P e.i B.j)
local notation "D₂" =>
  (induction B.r (dualCharacter (dualCharacter (μ x))) (dual (dual τ))
    (dualLie (contragredient hτ)) P e.i B.j)
local notation "ε₂" =>
  (compact_evaluation P e.i B.j B.r (dualCharacter (dualCharacter (μ x)))
    (dual (dual τ)) (dualLie (contragredient hτ)))
local notation "χ₂" => (halfTrace B.r (B.t (-a)) - dualCharacter (μ x) (-a) - ω)


variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V}
  {σ δ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V} {q₀ : IntertwiningMap (ρ.comp e.i) τ}

set_option maxHeartbeats 4900000 in
/-- A regular representative of the full Hom line at the given
parameter, with the greatest proper kernel and least nonzero image.

Blueprint: harish_chandra.standard_family
-/
theorem standard_family (ho : Opposite A B a)
    (hν : ∀ h Z, μ x (Q.adjoint h Z) = μ x Z) (hν₀ : ∀ U, μ x (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (hb : ExcludesRay ((D₊).differential (e.b a)) ((D₊).differential '' A.positiveDirections a)
      χ (LinearMap.ker (ε).toLinearMap))
    (hp : HasLeadingPairing (I).compatible e.i (A.positiveDirections a) (e.b a) χ)
    (hb₂ : ExcludesRay ((D₂).differential (e.b (-a)))
      ((D₂).differential '' B.positiveDirections (-a)) χ₂ (LinearMap.ker (ε₂).toLinearMap))
    (hp₂ : HasLeadingPairing (D₋).compatible e.i (B.positiveDirections (-a)) (e.b (-a)) χ₂)
    (h : IsCompactFamily P A.j A.r μ (fun _ ↦ d) σ q₀)
    (h' : IsCompactFamily P B.j B.r μ (fun _ ↦ d) δ q₀)
    {u : Ω} (hl : IsGradingLine e a (fun t : ℂ ↦ μ (t • u)))
    (hμ : ∀ Y, ∃ b : Module.Dual ℂ Ω, ∀ z, μ z Y - μ 0 Y = b z) :
    ∃ T : Hom ρ (σ x) ρ (δ x), T ≠ 0 ∧
      IsGreatest {S : Subrepresentation (joint ρ (σ x)) | S ≠ ⊤} (T.ker _ _) ∧
      IsLeast {S : Subrepresentation (joint ρ (δ x)) | S ≠ ⊥} (T.range _ _) ∧
      (T.range _ _).toRepresentation.IsIrreducible ∧
      (∀ U : Hom ρ (σ x) ρ (δ x), ∃! z : ℂ, U = z • T) ∧
      ∃ S : Set Ω, IsGenericAlong u S ∧
        IsRegularSpecialization (Algebra.adjoin ℂ
          (Set.range fun b : Module.Dual ℂ Ω ↦ (b : Ω → ℂ))) S x σ δ T := by
  obtain ⟨L,hk,hs,hc⟩ := jacquet_comparison A B (μ x) hτ ho hν hν₀ had hω hb hp hb₂ hp₂
  have he : Nonempty (Representation.Equiv (joint ρ (σ x)) X₊) := by
    rw [GK.joint_eq]
    obtain ⟨α,_⟩ := h.equiv A.sum x
    exact ⟨α⟩
  obtain ⟨α⟩ := he
  obtain ⟨β,_⟩ := h'.equiv B.sum x
  let T : Hom ρ (σ x) ρ (δ x) := transport α.symm β.symm 1 L
  have ht : IsLeast {S : Subrepresentation (joint ρ (δ x)) | S ≠ ⊥} (T.range _ _) :=
    transport_least α.symm β.symm 1 one_ne_zero L hs
  have hn : T ≠ 0 := by
    intro hz
    apply ht.1
    refine bot_unique fun v hv ↦ ?_
    obtain ⟨w,rfl⟩ := hv
    exact (show T w = 0 by rw [hz]; rfl)
  obtain ⟨hk',hs',hi,hu⟩ := transfer_line α.symm β.symm L hk hs (fun F ↦ (hc F).1) T hn
  exact ⟨T,hn,hk',hs',hi,hu,
    IsCompactFamily.standard_value hl ho hμ h h' hτ had T hk' hs' hu⟩

end Langlands.HarishChandra.Parabolic

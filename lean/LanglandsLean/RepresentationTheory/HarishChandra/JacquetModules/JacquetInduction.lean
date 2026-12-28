import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetImage
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetCharacter
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEvaluation
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSimplicity
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardFiniteness

/-! # The long intertwiner of an algebraic normalized induction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Existence of the restricted Casselman pairing at the indicated weight.
This condition concerns only the original module, the Levi and the grading.

Blueprint: harish_chandra.jacquet_induction
-/
def HasLeadingPairing {H K g V : Type*} [Group H] [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] {P : HarishChandraPair K g}
    {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
    (h : IsGKModule P ρ σ) (i : H →* K) (R : Set g) (a : g) (χ : ℂ) : Prop :=
  ∃ (ha : ∀ n, power (dualLie h '' R) n ≤ (power (dualLie h '' R) n).comap (dualLie h a))
    (B : V →ₗ[ℂ] Module.Dual ℂ (weightSpace ha χ)), IsLeadingPairing h i B

end Langlands.HarishChandra.Jacquet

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

set_option maxHeartbeats 2000000 in
/-- The two inputs concern the ordinary exponents of the dual induction
and the Casselman pairing. The morphism, its nonvanishing and the
properties of its image are conclusions.

Blueprint: harish_chandra.jacquet_induction
-/
theorem jacquet_induction (ho : Opposite A B a)
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (hb : ExcludesRay ((D₊).differential (e.b a)) ((D₊).differential '' A.positiveDirections a)
      χ (LinearMap.ker (ε).toLinearMap))
    (hp : HasLeadingPairing (I).compatible e.i (A.positiveDirections a) (e.b a) χ) :
    ∃ T : IntertwiningMap X₊ (O).obj.ρ,
      IsHarishChandraModule P (I).compact (I).differential ∧
      harishChandra P (GK.submodule (X := O) (T.range _ _)) ∧
      IsGreatest {S : Subrepresentation X₊ | S ≠ ⊤} (T.ker _ _) ∧
      (T.range _ _).toRepresentation.IsIrreducible ∧
      (∀ C : Subrepresentation X₊, C ≠ ⊤ →
        ∀ b : C.toRepresentation.IntertwiningMap (T.range _ _).toRepresentation, b = 0) ∧
      ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
        (π : Representation ℂ (FreeMonoid (K ⊕ g)) Z), π.IsIrreducible →
        ∀ q : IntertwiningMap X₊ π, Function.Surjective q →
          ∃! α : Representation.Equiv π (T.range _ _).toRepresentation,
            ∀ v, (α (q v)).val = T v := by

  have hr := regular_restriction (G := P.group) (D := Q.group) e.i e.pull e.point
  obtain ⟨δ,hs,hsep,b,hb,hb'⟩ := A.dual_quotient ν hτ hν hν₀ had hb
  let z := dualEvaluation (I).compatible e.i A.j A.r ν hτ δ
  have hz : ∃ f, z f ≠ 0 := by
    have := dual_nontrivial hτ
    obtain ⟨x,hx⟩ := exists_ne (0 : (finitePart τ.dual).toSubmodule)
    obtain ⟨f,hf⟩ := hs x
    exact ⟨f, fun h ↦ hx (hf.symm.trans (Subtype.ext h))⟩
  have hj (Z : l) : B.j (B.t Z) = A.j (A.t Z) := (B.jt Z).trans (A.jt Z).symm
  have hw := dualEvaluation_weight (I).compatible A ν hτ δ hω
  have hy := A.positive_eigen a
  rw [← B.jt a] at hp hw hy hb'
  obtain ⟨ha,L,hL⟩ := hp
  obtain ⟨T,hk,hT⟩ := jacquet_image (I).compatible e.i B.j B.r B.t ν τ d hr Q.reductive
    hτ.1 had B.rt (B.t a) ho.negative
    (fun k ↦ by rw [B.jt, e.equivariant, ho.fixed])
    (fun Z ↦ by rw [B.jt, B.jt, ← e.b.map_lie, ho.central, map_zero])
    hy (A.positive_compact ho.fixed) (fun Z ↦ by rw [B.jt]; exact A.positive_levi ho.central Z)
    z (dualEvaluation_group _ _ _ _ _ _ δ)
    (dualEvaluation_lie (I).compatible e.i A.j A.r ν hτ δ B.j B.r B.t A.t B.rt A.rt hj ho.trace_eq)
    (dualEvaluation_separates _ _ _ _ _ _ δ hsep) hz hw
    (dualEvaluation_radical _ A ν hτ δ a) ⟨b,hb, fun f hf ↦ hb' f (Subtype.ext hf)⟩ L hL
  have had' := finite_multiplicities P e.i A.j A.r ν τ d A.sum hr Q.reductive had
  exact ⟨T, harish_chandra_of_greatest (I).compatible had' _ hk,
    harish_chandra_range (I).compatible had' O T hk, hk, hT⟩

end Langlands.HarishChandra.Parabolic

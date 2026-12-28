import LanglandsLean.RepresentationTheory.HarishChandra.Duality.CanonicalDual
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.LongComparison
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicCharacters
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.IntertwinerTransport

/-! # Scalar comparison for two actual normalized inductions -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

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
  (hτ : IsGKModule Q τ d)

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "O" => (induction B.r ν τ d P e.i B.j)
local notation "D₋" => (induction B.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i B.j)
local notation "X₊" => (joint (I).compact (I).differential)
local notation "Xdual" => (joint (dual (O).compact) (dualLie (O).compatible))

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

/-- The pairing theorem using only the algebraic parabolic splitting
and the invariance and compact restriction of the character.

Blueprint: harish_chandra.comparison_induction
-/
theorem Splitting.dual_equiv
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (hadm : Q.group.FiniteMultiplicities τ) :
    Nonempty (Representation.Equiv (D₋).obj.ρ Xdual) := by
  have := P.finite
  have := Q.finite
  have : Module.Finite ℂ P.group.Lie := Module.Finite.of_injective P.embedding.toLinearMap P.injective
  obtain ⟨u, s, _, hs, hu, _, _, hc⟩ := B.iwasawa
  have hx : ∀ Y Z, B.j Y = P.embedding Z → ∃ U, B.r Y = Q.embedding U ∧
      ν (B.r Y) = 0 ∧ halfTrace B.r Y = 0 ∧
        ∀ f, Q.group.tangent U (e.pull f) = P.group.tangent Z f := by
    intro Y Z h
    obtain ⟨U, rfl, rfl⟩ := B.intersection Y Z h
    exact ⟨U, B.rt _, by rw [B.rt, hν₀], B.halfTrace_compact U, e.tangent U⟩
  have hy : ∀ h Y, ∃ W, B.j W = P.adjoint (e.i h) (B.j Y) ∧
      B.r W = Q.adjoint h (B.r Y) ∧ ν (B.r W) = ν (B.r Y) ∧
      halfTrace B.r W = halfTrace B.r Y := by
    intro h Y
    obtain ⟨W, hw, hr⟩ := B.stable h Y
    exact ⟨W, hw, hr, by rw [hr, hν], B.halfTrace_invariant h Y W hw⟩
  obtain ⟨a,_⟩ := canonical_dual P e.i B.j B.r B.t ν hτ hadm e.pull e.point u s B.rt hs hu hc
    trace_ad_zero trace_ad_zero trace_ad_zero hx hy
  exact ⟨a⟩

/-- The two applications of the image theorem needed to identify
the full space of homomorphisms between the inductions.

Blueprint: harish_chandra.comparison_induction
-/
theorem compare_induction
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (hadm : Q.group.FiniteMultiplicities τ)
    (T : IntertwiningMap X₊ (O).obj.ρ)
    (hk : IsGreatest {C : Subrepresentation X₊ | C ≠ ⊤} (T.ker _ _))
    (hm : ∀ C : Subrepresentation X₊, C ≠ ⊤ →
      ∀ b : C.toRepresentation.IntertwiningMap (T.range _ _).toRepresentation, b = 0)
    {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    {π : Representation ℂ (FreeMonoid (K ⊕ g)) Z}
    (T' : IntertwiningMap (joint (D₋).compact (D₋).differential) π)
    (hk' : IsGreatest {C | C ≠ ⊤} (T'.ker _ _)) :
    IsLeast {S : Subrepresentation (O).obj.ρ | S ≠ ⊥} (T.range _ _) ∧
    ∀ U : IntertwiningMap X₊ (O).obj.ρ, ∃! c : ℂ, U = c • T := by
  obtain ⟨a⟩ := B.dual_equiv ν hτ hν hν₀ hadm
  have a' : Representation.Equiv (joint (D₋).compact (D₋).differential) Xdual := by
    rw [GK.joint_eq]
    exact a
  have hn := (transport_greatest a' (Representation.Equiv.refl π) 1 T' one_ne_zero hk').1
  have hi := regular_restriction (G := P.group) (D := Q.group) e.i e.pull e.point
  have hx := finite_multiplicities P e.i A.j A.r ν τ d A.sum hi Q.reductive hadm
  have hy := finite_multiplicities P e.i B.j B.r ν τ d B.sum hi Q.reductive hadm
  have := irreducible_range T hk
  exact ⟨GK.least_of_dual O hy _ hn (T.range _ _),
    long_comparison (I).compatible hx O hy _ hn T hk hm⟩

end Langlands.HarishChandra.Parabolic

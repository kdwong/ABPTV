import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.SocleComparison
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.SimpleSocle
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardFiniteness
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.SimpleParameter

/-! # Scalar uniqueness for a long intertwining operator -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g}

set_option maxHeartbeats 650000 in
/-- A greatest proper submodule of the contragredient forces every
simple submodule to be the least nonzero submodule.

Blueprint: harish_chandra.long_comparison
-/
theorem GK.least_of_dual (Y : GK P) (ha : P.group.FiniteMultiplicities Y.compact)
    (N : Subrepresentation (joint (dual Y.compact) (dualLie Y.compatible)))
    (hn : IsGreatest {D | D ≠ ⊤} N)
    (S : Subrepresentation Y.obj.ρ) [S.toRepresentation.IsIrreducible] :
    IsLeast {C | C ≠ ⊥} S := by
  have aux (π : Representation ℂ (FreeMonoid (K ⊕ g)) Y.obj)
      (he : joint Y.compact Y.differential = π) (U : Subrepresentation π)
      [U.toRepresentation.IsIrreducible] : IsLeast {C | C ≠ ⊥} U := by
    subst π
    exact least_of_dual_greatest Y.compatible ha N hn U
  exact aux _ Y.joint_eq S

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- Schur's lemma in an arbitrary realization of an irreducible
Harish-Chandra module.

Blueprint: harish_chandra.long_comparison
-/
theorem scalar_automorphism (π : Representation ℂ (FreeMonoid (K ⊕ g)) V)
    (h : ∃ (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V),
      IsHarishChandraModule P ρ σ ∧ π = joint ρ σ)
    [π.IsIrreducible] (a : Representation.Equiv π π) : ∃ c : ℂ, ∀ x, a x = c • x := by
  obtain ⟨ρ, σ, h, rfl⟩ := h
  exact scalar_endomorphism P.reductive h.1.1 h.2.1 a.toIntertwiningMap

set_option quotPrecheck false
local notation "X" => joint ρ σ

set_option maxHeartbeats 1250000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Assume the head theorem for the standard module and the
contragredient of its opposite, and multiplicity one for the former.
Every map to the opposite module is then scalar times the long operator.

Blueprint: harish_chandra.long_comparison
-/
theorem long_comparison
    (h : IsGKModule P ρ σ) (ha : P.group.FiniteMultiplicities ρ)
    (Y : GK P) (hy : P.group.FiniteMultiplicities Y.compact)
    (N : Subrepresentation (joint (dual Y.compact) (dualLie Y.compatible)))
    (hn : IsGreatest {D | D ≠ ⊤} N)
    (T : IntertwiningMap X Y.obj.ρ)
    (hk : IsGreatest {C : Subrepresentation X | C ≠ ⊤} (T.ker _ _))
    (hm : ∀ C : Subrepresentation X, C ≠ ⊤ →
      ∀ b : C.toRepresentation.IntertwiningMap (T.range _ _).toRepresentation, b = 0)
    (U : IntertwiningMap X Y.obj.ρ) : ∃! c : ℂ, U = c • T := by
  have := irreducible_range T hk
  have hs := Y.least_of_dual hy N hn (T.range _ _)
  have hi := harish_chandra_range h ha Y T hk
  exact scalar_of_head_multiplicity T hs hm hk
    (scalar_automorphism (P := P) (T.range _ _).toRepresentation hi) U

end Langlands.HarishChandra

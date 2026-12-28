import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.IwasawaGrading
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSimplicity
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualAdmissible
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardFiniteness
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteCoinvariants

/-! # Ordinary coinvariants of a simple contragredient -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

open Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V u : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [HasCentralRadical ℂ g]
  [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} [(joint ρ σ).IsIrreducible]
  {i : u →ₗ⁅ℂ⁆ g} {a : Submodule ℂ g} {H : g} {B : Finset g}
  (hI : IsIwasawa P i a H B)

include hI in
/-- No finite generation hypothesis is needed for the inducing dual.

Blueprint: harish_chandra.simple_dual_coinvariants
-/
theorem IsIwasawa.simple_dual_coinvariants
    (h : IsGKModule P ρ σ) (ha : P.group.FiniteMultiplicities ρ)
    (M : Set g) (hs : Submodule.span ℂ (Set.range i) = Submodule.span ℂ M) :
    Module.Finite ℂ ((finitePart ρ.dual).toSubmodule ⧸ power (dualLie h '' M) 1) := by
  have := P.finite
  have := dual_irreducible h ha
  have hg := finite_generation_of_greatest (contragredient h) ⊥
    ⟨bot_ne_top,fun C hc ↦ ((eq_bot_or_eq_top C).resolve_right hc).le⟩
  have hc : IsHarishChandraModule P (dual ρ) (dualLie h) :=
    ⟨contragredient h,dual_admissible P.reductive h.1 ha,hg⟩
  have hu := congrArg (Submodule.map (dualLie h).toLinearMap) hs
  rw [Submodule.map_span,Submodule.map_span,← Set.range_comp] at hu
  have he : power (Set.range ((dualLie h).comp i)) = power (dualLie h '' M) :=
    power_eq_of_span hu
  rw [← he]
  exact finite_coinvariants _ (hI.good hc).finite

end Langlands.HarishChandra.Osborne

import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.TruncationLength
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.JointGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CompactChains

/-! # A finite first quotient and the two generation statements -/

noncomputable section

open LieAlgebra Module Polynomial Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g u V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} [HasCentralRadical ℂ g]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {i : u →ₗ⁅ℂ⁆ g} {a : Submodule ℂ g} {H : g} {B : Finset g}
  {b c : ℝ} (hI : Osborne.IsIwasawa P i a H B)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  {τ : Representation ℂ K W} {δ : g →ₗ⁅ℂ⁆ End ℂ W}

include hI in
/-- Finite generation of both members of an admissible contragredient
pair follows from the first coinvariants and ordinary bounds on one side.

Blueprint: harish_chandra.generation_from_truncation
-/
theorem HasBoundedExponents.finite_pair (hb : HasBoundedExponents ρ σ i H b c)
    (h : IsGKModule P ρ σ) (ha : P.group.FiniteMultiplicities ρ)
    (hf : Module.Finite ℂ (V ⧸ power (Set.range (σ.comp i)) 1))
    (hw : IsGKModule P τ δ) (ht : P.group.FiniteMultiplicities τ)
    (e : Representation.Equiv (joint ρ σ) (joint (dual τ) (dualLie hw))) :
    IsFinitelyGeneratedLieAction σ ∧ IsFinitelyGeneratedLieAction δ := by
  obtain ⟨hn,hd⟩ := hb.finite_length hI h ha hf
  exact ⟨finite_of_noetherian h ha hn,finite_of_noetherian hw ht
    (noetherian_of_dual_artinian hw (artinian_of_equiv e.symm hd))⟩

end Langlands.HarishChandra.Jacquet

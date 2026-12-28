import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Serre
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteGenerationEquiv

/-! # The Harish-Chandra property under change of realization -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.GK

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- An isomorphism from a Harish-Chandra module supplies both finiteness properties.

Blueprint: harish_chandra.harish_chandra_equiv
-/
theorem harish_chandra_equiv (X : GK P) (h : IsHarishChandraModule P ρ σ)
    (a : Representation.Equiv (joint ρ σ) X.obj.ρ) : harishChandra P X := by
  rw [← X.joint_eq] at a
  refine ⟨X.compact,X.differential,⟨X.compatible,?_,finite_generation_equiv a h.2.2⟩,X.joint_eq.symm⟩
  exact h.2.1.of_surjective (h.1.1.semisimple P.reductive) (Hom.group a.toIntertwiningMap)
    a.surjective

end Langlands.HarishChandra.GK

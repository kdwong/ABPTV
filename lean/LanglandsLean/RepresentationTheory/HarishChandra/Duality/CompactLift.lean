import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SemisimpleMultiplicity

/-! # Transposition of compact morphisms -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}

/-- Pullback by a compact endomorphism preserves the finite dual.

Blueprint: harish_chandra.compact_lift
-/
theorem finite_pullback (A : ρ.IntertwiningMap ρ) (f : (finitePart ρ.dual).toSubmodule) :
    ∃ g : (finitePart ρ.dual).toSubmodule, ∀ v, g.val v = f.val (A v) := by
  obtain ⟨U, hu, hU⟩ := f.property
  let a : U.toRepresentation.IntertwiningMap ρ.dual :=
    ⟨A.toLinearMap.dualMap.comp U.toSubmodule.subtype,
      fun k ↦ LinearMap.ext fun b ↦ LinearMap.ext fun v ↦ by
        change b.val (ρ k⁻¹ (A v)) = b.val (A (ρ k⁻¹ v))
        rw [A.isIntertwining]⟩
  let u : U.toSubmodule := ⟨f.val, hu⟩
  exact ⟨⟨a u, a.range _ _, ⟨u, rfl⟩, Module.Finite.range a.toLinearMap⟩, fun _ ↦ rfl⟩

end Langlands.HarishChandra

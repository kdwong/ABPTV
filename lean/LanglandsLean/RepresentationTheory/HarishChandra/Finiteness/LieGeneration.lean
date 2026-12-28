import LanglandsLean.RepresentationTheory.HarishChandra.Modules.JointActionGenerators
import LanglandsLean.RepresentationTheory.HarishChandra.EnvelopingAlgebras.Enveloping
import Mathlib.RingTheory.Finiteness.Basic

/-! # Finite generation under Lie generators -/

noncomputable section

open Langlands.RealCoveringGroups UniversalEnvelopingAlgebra

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
/-- A finite set of vectors generates over the enveloping algebra
exactly when it is contained in no proper Lie submodule.

Blueprint: harish_chandra.lie_generation
-/
theorem lie_generation_iff {g V : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) :
    IsFinitelyGeneratedLieAction σ ↔ ∃ S : Set V, S.Finite ∧
      ∀ U : Submodule ℂ V, S ⊆ U → (∀ X, U ≤ U.comap (σ X)) → U = ⊤ := by
  let R := UniversalEnvelopingAlgebra ℂ g
  let a := lift ℂ σ
  let : Module R V := Module.compHom V a.toRingHom
  have : IsScalarTower ℂ R V := ⟨fun c u v ↦ LinearMap.congr_fun (map_smul a c u) v⟩
  have hi (x : g) (v : V) : ι ℂ x • v = σ x v := envelopingAction_ι_apply _ _ _
  change Module.Finite R V ↔ _
  rw [Module.finite_def, Submodule.fg_def]
  constructor
  · rintro ⟨S,hs,he⟩
    refine ⟨S,hs,fun U hS h ↦ top_unique fun v hv ↦ ?_⟩
    have hv' : v ∈ Submodule.span R S := he.symm ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule R V))
    clear hv
    induction hv' using Submodule.span_induction with
    | mem _ hx => exact hS hx
    | zero => exact U.zero_mem
    | add _ _ _ _ hx hy => exact U.add_mem hx hy
    | smul u x _ hx =>
      exact TauCeti.UniversalEnvelopingAlgebra.smul_mem_of_forall_ι_smul_mem
        (P := U) (fun X w hw ↦ by rw [hi]; exact h X hw) u x hx
  rintro ⟨S,hs,h⟩
  let M := Submodule.span R S
  have ht : M.restrictScalars ℂ = ⊤ := by
    refine h _ (fun _ hx ↦ Submodule.subset_span hx) (fun X v hv ↦ ?_)
    change σ X v ∈ M
    rw [← hi]
    exact M.smul_mem _ hv
  exact ⟨S, hs, top_unique fun v _ ↦
    (show v ∈ M.restrictScalars ℂ from ht.symm ▸ Submodule.mem_top)⟩

end Langlands.HarishChandra

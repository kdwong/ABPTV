import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.LieGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.EnvelopingAlgebras.Noetherian

/-! # Invariant subspaces of finitely generated Lie modules -/

noncomputable section

open Langlands.RealCoveringGroups UniversalEnvelopingAlgebra

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V W u : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [LieRing u] [LieAlgebra ℂ u]
  {σ : u →ₗ⁅ℂ⁆ Module.End ℂ V} {δ : u →ₗ⁅ℂ⁆ Module.End ℂ W}

set_option backward.isDefEq.respectTransparency false in
/-- An injective morphism into a finitely generated Lie module suffices.

Blueprint: harish_chandra.submodule_lie_generation
-/
theorem lie_generation_of_embedding [Module.Finite ℂ u]
    (hg : IsFinitelyGeneratedLieAction δ) (i : V →ₗ[ℂ] W) (hi : Function.Injective i)
    (h : ∀ X v, i (σ X v) = δ X (i v)) : IsFinitelyGeneratedLieAction σ := by
  let R := UniversalEnvelopingAlgebra ℂ u
  let a := lift ℂ σ
  let b := lift ℂ δ
  let : Module R V := Module.compHom V a.toRingHom
  let : Module R W := Module.compHom W b.toRingHom
  have : Module.Finite R W := hg
  have := enveloping_noetherian u
  let f : V →ₗ[R] W :=
    { toFun := i
      map_add' := map_add i
      map_smul' := intertwines_of_generators a b i (fun X v ↦ by
        unfold a b
        rw [lift_ι_apply,lift_ι_apply,h]) }
  exact Module.Finite.of_injective f hi

/-- Restrict a Lie action to an invariant subspace.

Blueprint: harish_chandra.submodule_lie_generation
-/
theorem lie_restriction (U : Submodule ℂ V) (hs : ∀ X, U ≤ U.comap (σ X)) :
    ∃ τ : u →ₗ⁅ℂ⁆ Module.End ℂ U, ∀ X (v : U), (τ X v).val = σ X v.val := by
  refine ⟨{ toFun := fun X ↦ (σ X).restrict (hs X)
            map_add' := ?_, map_smul' := ?_, map_lie' := ?_ },fun X v ↦ rfl⟩
  · intro X Y
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact LinearMap.congr_fun (map_add σ X Y) v.val
  · intro c X
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact LinearMap.congr_fun (map_smul σ c X) v.val
  · intro X Y
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact LinearMap.congr_fun (σ.map_lie X Y) v.val

end Langlands.HarishChandra

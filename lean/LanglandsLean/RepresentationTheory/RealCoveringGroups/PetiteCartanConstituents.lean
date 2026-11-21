import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRestrictionClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerCorrespondence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootElementSpectral
import Mathlib.RepresentationTheory.FinGroupCharZero

/-! # Genuine constituents on the covering Cartan -/

noncomputable section

open Representation
open scoped MonoidAlgebra

namespace Langlands.RealCoveringGroups

/-- Every nonzero finite-dimensional representation of a finite group
contains an irreducible finite-dimensional representation.

Blueprint: unitary_shimura.petite_rotation_differential
-/
theorem exists_irreducible_fdRep_intertwiner_of_finite
    {G : Type*} {V : Type} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ G V) :
    ∃ (δ : FDRep ℂ G) (f : IntertwiningMap δ.ρ ρ),
      Representation.IsIrreducible δ.ρ ∧ Function.Injective f := by
  let : Nontrivial ρ.asModule := ρ.asModuleEquiv.toEquiv.nontrivial
  obtain ⟨N, hN⟩ := IsSemisimpleModule.exists_simple_submodule ℂ[G] ρ.asModule
  let σ := Representation.ofModule' (k := ℂ) (G := G) N
  let l : N →ₗ[ℂ] V := ρ.asModuleEquiv.toLinearMap.comp (N.subtype.restrictScalars ℂ)
  have hl : Function.Injective l := ρ.asModuleEquiv.injective.comp N.subtype_injective
  have : Module.Finite ℂ N := FiniteDimensional.of_injective l hl
  have hσ : Representation.IsIrreducible σ := by
    rw [Representation.irreducible_iff_isSimpleModule_asModule]
    let L : σ.asModule ≃ₗ[ℂ[G]] N :=
      { toAddEquiv := σ.asModuleEquiv.toAddEquiv
        map_smul' := fun r x ↦ by
          change σ.asAlgebraHom r (σ.asModuleEquiv x) = r • σ.asModuleEquiv x
          rw [show σ.asAlgebraHom = Algebra.lsmul ℂ ℂ N from
            (MonoidAlgebra.lift ℂ (N →ₗ[ℂ] N) G).apply_symm_apply _]
          rfl }
    exact (LinearEquiv.isSimpleModule_iff L).mpr hN
  let f : IntertwiningMap σ ρ := ⟨l, by
    intro g
    ext v
    change (σ g v).val = ρ g v.val
    have h : (σ g v).val = (MonoidAlgebra.single g (1 : ℂ) • v.val : ρ.asModule) := by
      simp only [σ, Representation.ofModule', MonoidAlgebra.lift_symm_apply]
      rfl
    rw [h, Representation.single_smul, one_smul]
    rfl⟩
  exact ⟨FDRep.of σ, f, hσ, hl⟩

end Langlands.RealCoveringGroups


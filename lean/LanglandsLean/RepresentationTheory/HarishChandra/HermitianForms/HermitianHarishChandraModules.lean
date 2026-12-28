import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraModules
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.InvariantHermitianForms

/-!
# Hermitian and unitarizable Harish-Chandra modules

Let L be the specified real form of the Lie algebra and let r be the
inclusion of the compact real form in the algebraic group. The invariance
conditions concern L and the restriction of the rational action along r.
The definitions make sense along any group homomorphism r.
-/

namespace Langlands.RealCoveringGroups

section Forms

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Strict positivity on every nonzero diagonal implies nondegeneracy in
both arguments of the existing sesquilinear form.

Blueprint: unitary_shimura.hermitian_harish_chandra_modules
-/
theorem nondegenerate_of_re_pos (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hpos : ∀ v : V, v ≠ 0 → 0 < (h v v).re) : h.Nondegenerate := by
  constructor
  · intro v hv
    by_contra hv0
    have hp := hpos v hv0
    rw [hv v] at hp
    exact (lt_irrefl 0) hp
  · intro v hv
    by_contra hv0
    have hp := hpos v hv0
    rw [hv v] at hp
    exact (lt_irrefl 0) hp

end Forms

section Groups

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {C K L V : Type*} [Group C] [Group K] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  (P : HarishChandraPair K (ℂ ⊗[ℝ] L)) (r : C →* K)
  (ρ : Representation ℂ K V) (σ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- The specified nondegenerate invariant Hermitian form makes the given full
Harish-Chandra module a Hermitian Harish-Chandra module.

Blueprint: unitary_shimura.hermitian_harish_chandra_modules
-/
def IsHermitianHarishChandraModule
    (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  IsHarishChandraModule P ρ σ ∧
    IsInvariantHermitianForm (ρ.comp r) (realLieAction σ) h ∧ h.Nondegenerate

/-- A unitarizable Harish-Chandra module retains the full Harish-Chandra
condition and admits an invariant positive definite form for its actual
compact action and the real restriction of its specified complex Lie action.

Blueprint: unitary_shimura.hermitian_harish_chandra_modules
-/
def IsUnitarizableHarishChandraModule : Prop :=
  IsHarishChandraModule P ρ σ ∧
    IsUnitarizable (ρ.comp r) (realLieAction σ)

/-- Unitarizability is exactly existence of a positive definite form giving a
Hermitian Harish-Chandra module. Positivity supplies nondegeneracy.

Blueprint: unitary_shimura.hermitian_harish_chandra_modules
-/
theorem isUnitarizableHarishChandraModule_iff :
    IsUnitarizableHarishChandraModule P r ρ σ ↔
      ∃ h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ,
        IsHermitianHarishChandraModule P r ρ σ h ∧
          ∀ v : V, v ≠ 0 → 0 < (h v v).re := by
  constructor
  · rintro ⟨hHC, hunit⟩
    obtain ⟨h, hinv, hpos⟩ := (isUnitarizable_iff (ρ.comp r) (realLieAction σ)).mp hunit
    exact ⟨h, ⟨hHC, hinv, nondegenerate_of_re_pos h hpos⟩, hpos⟩
  · rintro ⟨h, ⟨hHC, hinv, _⟩, hpos⟩
    exact ⟨hHC, (isUnitarizable_iff (ρ.comp r) (realLieAction σ)).mpr ⟨h, hinv, hpos⟩⟩

end Groups

end Langlands.RealCoveringGroups

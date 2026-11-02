import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianForms

/-!
# Hermitian and unitarizable Harish-Chandra modules

The home node is `unitary_shimura.hermitian_harish_chandra_modules`, in
`RepresentationTheory.RealCoveringGroups`. The full existing Harish-Chandra
condition is retained. The forms, their nondegeneracy, and the real action of
the complexified tangent Lie algebra are the existing constructions.
No new representation, form, or module carrier is introduced.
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

open scoped Manifold ContDiff TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {EG HG G EK HK K V : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  [CompactSpace K] [T2Space G] [T2Space K]
  [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EK]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact (inferInstance : ENat.LEInfty (3 : ℕ∞ω)).out)

/-- The specified nondegenerate invariant Hermitian form makes the given full
Harish-Chandra module a Hermitian Harish-Chandra module.

Blueprint: unitary_shimura.hermitian_harish_chandra_modules
-/
def IsHermitianHarishChandraModule (i : K →* G) (ρ : Representation ℂ K V)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra IG G) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  IsHarishChandraModule (IG := IG) (IK := IK) i ρ σ ∧
    IsInvariantHermitianForm ρ (realLieAction σ) h ∧ h.Nondegenerate

/-- A unitarizable Harish-Chandra module retains the full Harish-Chandra
condition and admits an invariant positive definite form for its actual
compact action and the real restriction of its specified complex Lie action.

Blueprint: unitary_shimura.hermitian_harish_chandra_modules
-/
def IsUnitarizableHarishChandraModule (i : K →* G) (ρ : Representation ℂ K V)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra IG G) →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  IsHarishChandraModule (IG := IG) (IK := IK) i ρ σ ∧
    IsUnitarizable ρ (realLieAction σ)

/-- The underlying module retains all Harish-Chandra hypotheses.

Blueprint: unitary_shimura.hermitian_harish_chandra_modules
-/
theorem IsHermitianHarishChandraModule.isHarishChandraModule
    {i : K →* G} {ρ : Representation ℂ K V}
    {σ : (ℂ ⊗[ℝ] GroupLieAlgebra IG G) →ₗ⁅ℂ⁆ Module.End ℂ V}
    {h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hh : IsHermitianHarishChandraModule (IG := IG) (IK := IK) i ρ σ h) :
    IsHarishChandraModule (IG := IG) (IK := IK) i ρ σ := hh.1

/-- The specified Hermitian form satisfies both actual invariance equations.

Blueprint: unitary_shimura.hermitian_harish_chandra_modules
-/
theorem IsHermitianHarishChandraModule.isInvariantHermitianForm
    {i : K →* G} {ρ : Representation ℂ K V}
    {σ : (ℂ ⊗[ℝ] GroupLieAlgebra IG G) →ₗ⁅ℂ⁆ Module.End ℂ V}
    {h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hh : IsHermitianHarishChandraModule (IG := IG) (IK := IK) i ρ σ h) :
    IsInvariantHermitianForm ρ (realLieAction σ) h := hh.2.1

/-- The Hermitian Harish-Chandra condition includes nondegeneracy of the form.

Blueprint: unitary_shimura.hermitian_harish_chandra_modules
-/
theorem IsHermitianHarishChandraModule.nondegenerate
    {i : K →* G} {ρ : Representation ℂ K V}
    {σ : (ℂ ⊗[ℝ] GroupLieAlgebra IG G) →ₗ⁅ℂ⁆ Module.End ℂ V}
    {h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hh : IsHermitianHarishChandraModule (IG := IG) (IK := IK) i ρ σ h) :
    h.Nondegenerate := hh.2.2

/-- Unitarizability is exactly existence of a positive definite form giving a
Hermitian Harish-Chandra module; positivity supplies nondegeneracy.

Blueprint: unitary_shimura.hermitian_harish_chandra_modules
-/
theorem isUnitarizableHarishChandraModule_iff
    (i : K →* G) (ρ : Representation ℂ K V)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra IG G) →ₗ⁅ℂ⁆ Module.End ℂ V) :
    IsUnitarizableHarishChandraModule (IG := IG) (IK := IK) i ρ σ ↔
      ∃ h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ,
        IsHermitianHarishChandraModule (IG := IG) (IK := IK) i ρ σ h ∧
          ∀ v : V, v ≠ 0 → 0 < (h v v).re := by
  constructor
  · rintro ⟨hHC, hunit⟩
    obtain ⟨h, hinv, hpos⟩ := (isUnitarizable_iff ρ (realLieAction σ)).mp hunit
    exact ⟨h, ⟨hHC, hinv, nondegenerate_of_re_pos h hpos⟩, hpos⟩
  · rintro ⟨h, ⟨hHC, hinv, _⟩, hpos⟩
    exact ⟨hHC, (isUnitarizable_iff ρ (realLieAction σ)).mpr ⟨h, hinv, hpos⟩⟩

end Groups

end Langlands.RealCoveringGroups

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth and compact-finite induced functions

The space consists of smooth left-equivariant functions whose translates
under the specified compact subgroup lie in a finite-dimensional invariant
subspace. The left equivariance and right translation are Mathlib's existing
`Representation.coindV` and `Representation.coind`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

section FiniteVectors

variable {K V W : Type*} [Monoid K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- A vector is compact-finite if it belongs to a finite-dimensional invariant
subspace. These vectors form a subrepresentation.

Blueprint: unitary_shimura.smooth_compact_realization
-/
def kFiniteVectors (ρ : Representation ℂ K V) : Subrepresentation ρ where
  toSubmodule :=
    { carrier := {v | ∃ S : Subrepresentation ρ, v ∈ S ∧ Module.Finite ℂ S.toSubmodule}
      zero_mem' := ⟨⊥, (⊥ : Submodule ℂ V).zero_mem, by
        change Module.Finite ℂ (⊥ : Submodule ℂ V)
        infer_instance⟩
      add_mem' := fun ⟨S, hx, hS⟩ ⟨T, hy, hT⟩ ↦ by
        let := hS
        let := hT
        refine ⟨S ⊔ T, Submodule.mem_sup.mpr ⟨_, hx, _, hy, rfl⟩, ?_⟩
        change Module.Finite ℂ ↑(S.toSubmodule ⊔ T.toSubmodule)
        infer_instance
      smul_mem' := fun c _ ⟨S, hx, hS⟩ ↦ ⟨S, S.toSubmodule.smul_mem c hx, hS⟩ }
  apply_mem_toSubmodule k _ := fun ⟨S, hx, hS⟩ ↦ ⟨S, S.apply_mem_toSubmodule k hx, hS⟩

/-- The image of a compact-finite vector under an intertwiner is compact-finite. -/
theorem map_mem_kFiniteVectors {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
    (f : Representation.IntertwiningMap ρ τ) {v : V} (hv : v ∈ kFiniteVectors ρ) :
    f v ∈ kFiniteVectors τ := by
  obtain ⟨S, hvS, hS⟩ := hv
  let := hS
  let fS : Representation.IntertwiningMap S.toRepresentation τ :=
    ⟨f.toLinearMap.comp S.toSubmodule.subtype, fun k ↦ by
      ext w
      exact f.isIntertwining ρ τ k w.val⟩
  exact ⟨fS.range, ⟨⟨v, hvS⟩, rfl⟩, Module.Finite.range fS.toLinearMap⟩

end FiniteVectors

section Smooth

variable {EG HG G K B V : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [Monoid K] [Monoid B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
  (i : K →* G) (φ : B →* G) (σ : Representation ℂ B V)

/-- The compact-finite smooth vectors of the equivariant-function representation.

Blueprint: unitary_shimura.smooth_compact_realization
-/
def smoothFiniteCoinducedSubrepresentation :
    Subrepresentation ((Representation.coind φ σ).comp i) where
  toSubmodule :=
    { carrier := {f | ContMDiff IG 𝓘(ℝ, V) ∞ f.val ∧
        f ∈ kFiniteVectors ((Representation.coind φ σ).comp i)}
      zero_mem' := ⟨contMDiff_const, (kFiniteVectors _).toSubmodule.zero_mem⟩
      add_mem' := fun hf hg ↦
        ⟨hf.1.add hg.1, (kFiniteVectors _).toSubmodule.add_mem hf.2 hg.2⟩
      smul_mem' := fun c f hf ↦ by
        let : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
        let L : V →L[ℝ] V :=
          ((c • (LinearMap.id : V →ₗ[ℂ] V)).restrictScalars ℝ).toContinuousLinearMap
        exact ⟨L.contMDiff.comp hf.1, (kFiniteVectors _).toSubmodule.smul_mem c hf.2⟩ }
  apply_mem_toSubmodule k f hf := by
    refine ⟨?_, (kFiniteVectors _).apply_mem_toSubmodule k hf.2⟩
    exact hf.1.comp (contMDiff_id.mul contMDiff_const)

end Smooth

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteCompactIntertwinerLifting
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.SphericalHermitianUniqueness
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.CompactUnitarityDetection

/-! # The spherical unitarity detection hypothesis for a compact family -/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]

/-- For a normalized invariant Hermitian form on an irreducible spherical
module, a supplied detection implication has a converse by spherical
uniqueness of the invariant form. This elementary lemma does not admit
any instance of detection. In applications of Theorem 13.23, its family
is the full spherical petite family; passage to a table is separate. -/
theorem spherical_unitarizable_iff_nonnegative_on_compactFamily
    {E H L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K] [T2Space K] [CompactSpace K]
    [LieRing L] [LieAlgebra ℝ L] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (F : Set (FDRep ℂ K))
    (ρ : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → ρ k v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hsph : Module.finrank ℂ ρ.invariants = 1)
    (v : ρ.invariants) (hv : v ≠ 0)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : IsInvariantHermitianForm ρ σ B)
    (hpos : 0 < (B (v : V) (v : V)).re)
    (hdetect : IsNonnegativeOnCompactFamily F ρ B → IsUnitarizable ρ σ) :
    IsUnitarizable ρ σ ↔ IsNonnegativeOnCompactFamily F ρ B := by
  refine ⟨?_, hdetect⟩
  intro hunit τ hτ x hx
  by_cases hx₀ : x = 0
  · simp [hx₀]
  · let : IsTopologicalGroup K := topologicalGroup_of_lieGroup (I := I) (n := ∞)
    exact (sphericalHermitianForm_pos_def_of_isUnitarizable ρ σ
      (isSemisimpleRepresentation_of_smoothLocallyFinite ρ hρ) hirr hsph v hv B hB hpos
      hunit x hx₀).le

end Langlands.RealCoveringGroups

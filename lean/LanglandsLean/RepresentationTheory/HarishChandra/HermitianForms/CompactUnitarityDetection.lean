import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.InvariantHermitianForms
import Mathlib.RepresentationTheory.FDRep

/-!
# Normalization and unitarity on compact types (ABPTV Definition 13.11)

The home entry is `unitary_shimura.unitarity_detection`.
The isotypic subspace of a compact representation is the sum of the images
of all intertwiners from that representation. Unitarity on a family is the
existing `IsNonnegativeOnCompactFamily` predicate. A normalized invariant
Hermitian form is nondegenerate and positive on the distinguished isotypic
subspace. Existence of such a form is a separate assertion.

## Conversion glossary

Real scalar multiplication of a complex sesquilinear form is expressed
using the scalar `Complex.ofReal c`. No new form or representation is used.
-/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {K L U V : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- Nonnegativity on the isotypic subspaces of a family of compact
representations. The isotypic subspace is the sum of all images of
intertwining maps from the designated compact representation.

Blueprint: unitary_shimura.unitarity_detection
-/
def IsNonnegativeOnCompactFamily (F : Set (FDRep ℂ K))
    (ρ : Representation ℂ K V) (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  ∀ τ ∈ F, ∀ v ∈ (⨆ j : IntertwiningMap τ.ρ ρ, j.toLinearMap.range), 0 ≤ (B v v).re

/-- An invariant Hermitian form is normalized at the distinguished compact
type when it is nondegenerate and positive definite on that isotypic subspace.

Blueprint: unitary_shimura.unitarity_detection
-/
def IsNormalizedHermitianForm (μ : Representation ℂ K U) (ρ : Representation ℂ K V)
    (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V) (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  IsInvariantHermitianForm ρ σ B ∧ B.Nondegenerate ∧
    ∀ v ∈ (⨆ j : IntertwiningMap μ ρ, j.toLinearMap.range),
      v ≠ 0 → 0 < (B v v).re

omit [Module ℝ V] [IsScalarTower ℝ ℂ V] in
/-- Nonnegativity on a compact family is inherited by every subfamily. -/
theorem IsNonnegativeOnCompactFamily.mono
    {F F' : Set (FDRep ℂ K)} {ρ : Representation ℂ K V}
    {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (h : IsNonnegativeOnCompactFamily F' ρ B)
    (hFF' : F ⊆ F') : IsNonnegativeOnCompactFamily F ρ B :=
  fun τ hτ ↦ h τ (hFF' hτ)

omit [Module ℝ V] [IsScalarTower ℝ ℂ V] in
/-- Failure of unitarity on a family means strict negativity on a vector
in one of the designated isotypic subspaces.

Blueprint: unitary_shimura.unitarity_detection
-/
theorem not_isNonnegativeOnCompactFamily_iff
    (F : Set (FDRep ℂ K)) (ρ : Representation ℂ K V)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) :
    ¬ IsNonnegativeOnCompactFamily F ρ B ↔
      ∃ τ ∈ F, ∃ v ∈ (⨆ j : IntertwiningMap τ.ρ ρ, j.toLinearMap.range),
        (B v v).re < 0 := by
  classical
  simp only [IsNonnegativeOnCompactFamily, not_forall, not_le, exists_prop]

omit [Module ℝ V] [IsScalarTower ℝ ℂ V] in
/-- Multiplication by a positive real scalar does not alter unitarity on
any compact family.

Blueprint: unitary_shimura.unitarity_detection
-/
theorem isNonnegativeOnCompactFamily_smul_iff
    (F : Set (FDRep ℂ K)) (ρ : Representation ℂ K V)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (c : ℝ) (hc : 0 < c) :
    IsNonnegativeOnCompactFamily F ρ ((c : ℂ) • B) ↔
      IsNonnegativeOnCompactFamily F ρ B := by
  have he (v : V) : (((c : ℂ) • B) v v).re = c * (B v v).re := by
    change ((c : ℂ) * B v v).re = _
    simp [Complex.mul_re]
  constructor
  · intro h τ hτ v hv
    have hp := h τ hτ v hv
    rw [he] at hp
    exact nonneg_of_mul_nonneg_right hp hc
  · intro h τ hτ v hv
    rw [he]
    exact mul_nonneg hc.le (h τ hτ v hv)

/-- Under the normalized-form criterion of Theorem 13.10, detection for a
given Hermitian constituent is equivalent to finding a negative vector
whenever the constituent is not unitarizable.

Blueprint: unitary_shimura.unitarity_detection
-/
theorem unitarizable_iff_nonnegative_iff_negative_witness
    (F : Set (FDRep ℂ K)) (ρ : Representation ℂ K V)
    (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V) (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (h13_10 : IsUnitarizable ρ σ → IsNonnegativeOnCompactFamily Set.univ ρ B) :
    (IsUnitarizable ρ σ ↔ IsNonnegativeOnCompactFamily F ρ B) ↔
      (¬ IsUnitarizable ρ σ →
        ∃ τ ∈ F, ∃ v ∈ (⨆ j : IntertwiningMap τ.ρ ρ, j.toLinearMap.range),
          (B v v).re < 0) := by
  constructor
  · intro h hn
    exact (not_isNonnegativeOnCompactFamily_iff F ρ B).mp (fun hp ↦ hn (h.mpr hp))
  · intro h
    refine ⟨fun hu ↦ (h13_10 hu).mono (Set.subset_univ F), ?_⟩
    intro hp
    by_contra hn
    exact ((not_isNonnegativeOnCompactFamily_iff F ρ B).mpr (h hn)) hp

end Langlands.RealCoveringGroups

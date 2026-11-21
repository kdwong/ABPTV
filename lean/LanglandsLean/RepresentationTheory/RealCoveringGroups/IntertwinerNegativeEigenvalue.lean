import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactUnitarityDetection
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.RepresentationTheory.Irreducible

/-!
# Negative eigenvalues and detection of unitarity

The home entry is `unitary_shimura.unitarity_detection`.
For a Hermitian constituent at a real dominant parameter, Theorem 13.10
provides the criterion using all normalized long intertwining matrices.
The comparison below retains that criterion and the identification of the
restricted forms as explicit hypotheses. It proves the negative-eigenvalue
formulation following ABPTV Definition 13.11, including zero-dimensional
multiplicity spaces and singular positive semidefinite matrices.

The matrices are expressed in orthonormal bases of the multiplicity spaces.
No construction or existence theorem for standard intertwiners is asserted.
-/

noncomputable section

open scoped ComplexOrder

namespace Langlands.RealCoveringGroups

/-- A Hermitian matrix fails to be positive semidefinite precisely when
it has a strictly negative eigenvalue.

Blueprint: unitary_shimura.unitarity_detection
-/
theorem not_posSemidef_iff_negative_eigenvalue
    {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℂ) (hT : T.IsHermitian) :
    ¬ T.PosSemidef ↔ ∃ i : n, hT.eigenvalues i < 0 := by
  rw [hT.posSemidef_iff_eigenvalues_nonneg]
  simp only [Pi.le_def, Pi.zero_apply, not_forall, not_le]

attribute [local instance] LieRing.ofAssociativeRing

variable {K L V : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- For a Hermitian constituent to which Theorem 13.10 applies, the
detection equivalence on a compact family is equivalent to the existence
of a negative eigenvalue on that family whenever the constituent is
nonunitarizable. The long-operator criterion and the restriction of its
form to the designated multiplicity spaces are explicit hypotheses.

Blueprint: unitary_shimura.unitarity_detection
-/
theorem unitarizable_iff_nonnegative_iff_negative_eigenvalue
    (F : Set (FDRep ℂ K)) (hF : ∀ τ ∈ F, Representation.IsIrreducible τ.ρ)
    (ρ : Representation ℂ K V)
    (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V) (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (n : FDRep ℂ K → ℕ)
    (T : ∀ τ : FDRep ℂ K, Matrix (Fin (n τ)) (Fin (n τ)) ℂ)
    (hT : ∀ τ, (T τ).IsHermitian)
    (h13_10 : IsUnitarizable ρ σ ↔
      ∀ τ : FDRep ℂ K, Representation.IsIrreducible τ.ρ → (T τ).PosSemidef)
    (hrestriction : IsNonnegativeOnCompactFamily F ρ b ↔
      ∀ τ ∈ F, (T τ).PosSemidef) :
    (IsUnitarizable ρ σ ↔ IsNonnegativeOnCompactFamily F ρ b) ↔
      (¬ IsUnitarizable ρ σ → ∃ τ ∈ F, ∃ i : Fin (n τ), (hT τ).eigenvalues i < 0) := by
  classical
  have hnegative : (¬ IsNonnegativeOnCompactFamily F ρ b) ↔
      ∃ τ ∈ F, ∃ i : Fin (n τ), (hT τ).eigenvalues i < 0 := by
    rw [hrestriction]
    simp only [not_forall, exists_prop, not_posSemidef_iff_negative_eigenvalue _ (hT _)]
  constructor
  · intro h hn
    exact hnegative.mp (fun hp ↦ hn (h.mpr hp))
  · intro h
    refine ⟨fun hu ↦ hrestriction.mpr (fun τ hτ ↦ h13_10.mp hu τ (hF τ hτ)), ?_⟩
    intro hp
    by_contra hn
    exact (hnegative.mpr (h hn)) hp

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.ExteriorPowerOrbit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.NormedAlgebraConjugation

/-!
# Compact conjugation of solvable Lie subalgebras

## Knowledge base

The geometric prerequisites of Proposition 5.2.
-/

noncomputable section

open Module Set

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [FiniteDimensional ℂ A]

/-- For a compact group of units acting by conjugation, a decomposition
into compact tangent directions and directions in a self-normalizing Lie
subalgebra gives a compact conjugation carrying a solvable Lie subalgebra
into the self-normalizing one. -/
theorem exists_compact_conjugation_lieSubalgebra_le
    (U : Subgroup Aˣ) (hU : IsCompact (U : Set Aˣ))
    (l b b₀ : LieSubalgebra ℂ A) [LieAlgebra.IsSolvable b]
    (hconj : ∀ u ∈ U, ∀ X ∈ b, (↑u⁻¹ : A) * X * ↑u ∈ l)
    (hnorm : ∀ X ∈ l, (∀ Z ∈ b₀, ⁅X, Z⁆ ∈ b₀) → X ∈ b₀)
    (hdecomp : ∀ u ∈ U, ∀ X ∈ b, ∃ Y Z : A,
      (↑u⁻¹ : A) * X * ↑u = Y + Z ∧
      (∀ t : ℝ, ∃ q ∈ U, (↑q : A) = NormedSpace.exp (t • Y)) ∧ Z ∈ b₀) :
    ∃ u ∈ U, ∀ X ∈ b, (↑u⁻¹ : A) * X * ↑u ∈ b₀ := by
  let R := continuousUnitsConjugation (A := A)
  let J := U.map R
  have hJ : IsCompact (J : Set (A →L[ℂ] A)ˣ) := hU.image continuous_continuousUnitsConjugation
  let e := Module.finBasis ℂ b₀
  let v (i : Fin (finrank ℂ b₀)) : A := (e i : A)
  have hv : LinearIndependent ℂ v := e.linearIndependent.map' b₀.toSubmodule.subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hvspan : Submodule.span ℂ (Set.range v) = b₀.toSubmodule := by
    change Submodule.span ℂ (Set.range (b₀.toSubmodule.subtype ∘ e)) = b₀.toSubmodule
    rw [Set.range_comp, ← Submodule.map_span, e.span_eq, Submodule.map_top, Submodule.range_subtype]
  let f : b →ₗ⁅ℂ⁆ (A →L[ℂ] A) := continuousCommutator.comp b.incl
  have htransport (u : Aˣ) (X : b) :
      (↑(R u)⁻¹ : A →L[ℂ] A) * f X * ↑(R u) =
        continuousCommutator ((↑u⁻¹ : A) * X * ↑u) := by
    rw [← map_inv R]
    exact continuousCommutator_conjugation u X
  obtain ⟨g, ⟨u, hu, rfl⟩, hstab⟩ := exists_invariant_subspace_of_compact_exteriorOrbit
    f J hJ (Module.finBasis ℂ A) hv (by
      rintro _ ⟨u, hu, rfl⟩ X
      obtain ⟨Y, Z, hYZ, hY, hZ⟩ := hdecomp u hu X X.property
      refine ⟨continuousCommutator Y, continuousCommutator Z, ?_, ?_, ?_⟩
      · rw [htransport, hYZ, map_add]
      · intro t
        obtain ⟨q, hq, hqval⟩ := hY t
        refine ⟨R q, ⟨q, hq, rfl⟩, ?_⟩
        rw [continuousUnitsConjugation_exp _ q hqval]
        change NormedSpace.exp (continuousCommutator ((t : ℂ) • Y)) =
          NormedSpace.exp ((t : ℂ) • continuousCommutator Y)
        rw [map_smul]
      · rw [hvspan]
        intro x hx
        exact b₀.lie_mem hZ hx)
  refine ⟨u, hu, fun X hX ↦ hnorm _ (hconj u hu X hX) fun Z hZ ↦ ?_⟩
  have hZv : Z ∈ Submodule.span ℂ (Set.range v) := hvspan.symm ▸ hZ
  have h := hstab ⟨X, hX⟩ Z hZv
  change ((↑(R u)⁻¹ : A →L[ℂ] A) * f ⟨X, hX⟩ * ↑(R u)) Z ∈ _ at h
  rw [htransport, hvspan] at h
  exact h


end Langlands.RealCoveringGroups

import LanglandsLean.AlgebraicGroups.RootData.StandardTypeCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.StandardLongRootFamilies

/-!
# All-long families supplied by the original classified Cartan type

Home node: unitary_shimura.classified_long_root_families.
The coordinate roots, canonical metric, and self-centralizing family are
conclusions, not independent hypotheses on the original component.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section

open Module LieAlgebra LieModule Langlands.RootData
open scoped Classical

namespace Langlands.RealCoveringGroups

/-- The original even-B, C or F4 Cartan type supplies every hypothesis
of the all-long family used in the original ideal short-root comparisons.

Blueprint: unitary_shimura.classified_long_root_families
-/
theorem exists_selfCentralizing_maximal_family_of_classified_type
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ H : a, θ (H : L) = -(H : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ α, φ α ≠ 0)
    (he : ∀ α, φ α sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θ (φ α X))
    (Δ : (IsKilling.rootSystem a).Base)
    (ht : (∃ m : ℕ, 0 < m ∧ TauCeti.HasCartanType (IsKilling.rootSystem a) Δ (.B (2 * m))) ∨
      (∃ n : ℕ, 0 < n ∧ TauCeti.HasCartanType (IsKilling.rootSystem a) Δ (.C n)) ∨
      TauCeti.HasCartanType (IsKilling.rootSystem a) Δ .F4) :
    ∃ S : Finset a.root,
      (↑S : Set a.root).Pairwise (IsKilling.rootSystem a).IsStronglyOrthogonal ∧
      (∀ i ∈ S, ∀ j, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j ≤
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i) ∧
      (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)) = ⊥ ∧
      ∀ X : fixedLieSubalgebra θ,
        (∀ j ∈ S, ⁅normalizedRootGenerator (φ j), (X : L)⁆ = 0) →
          (X : L) ∈ Submodule.span ℝ
            ((fun j ↦ normalizedRootGenerator (φ j)) '' (↑S : Set a.root)) := by
  rcases ht with ⟨m, hm, ht⟩ | ⟨n, hn, ht⟩ | ht
  · obtain ⟨e, c, hc, hroots, hform⟩ :=
      exists_canonical_coordinates_of_hasCartanType_B_even (IsKilling.rootSystem a) Δ hm ht
    exact exists_selfCentralizing_maximal_family_of_rootSetB_even
      a θ ha φ hφ he hτ e c hc (by
        intro i j
        by_cases hij : i = j <;> simpa only [hij, ↓reduceIte] using hform i j) hroots
  · obtain ⟨e, c, hc, hroots, hform⟩ :=
      exists_canonical_coordinates_of_hasCartanType_C (IsKilling.rootSystem a) Δ hn ht
    exact exists_selfCentralizing_maximal_family_of_rootSetC
      a θ ha φ hφ he hτ e c hc (by
        intro i j
        by_cases hij : i = j <;> simpa only [hij, ↓reduceIte] using hform i j) hroots
  · obtain ⟨e, c, hc, hroots, hform⟩ :=
      exists_canonical_coordinates_of_hasCartanType_F4 (IsKilling.rootSystem a) Δ ht
    exact exists_selfCentralizing_maximal_family_of_rootSetF4
      a θ ha φ hφ he hτ e c hc hform hroots

end Langlands.RealCoveringGroups

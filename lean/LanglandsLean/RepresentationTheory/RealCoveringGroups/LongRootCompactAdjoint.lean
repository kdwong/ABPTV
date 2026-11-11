import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRootBasis
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootSubspaceCompactAdjoint

/-! # The compact adjoint operator of a root of maximal length -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [IsKilling ℝ L] (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]

/-- On the fixed Lie subalgebra, the compact adjoint operator of a root
of maximal length satisfies the polynomial (t^3+t).

Blueprint: unitary_shimura.long_root_compact_adjoint
-/
theorem long_root_compact_adjoint_cubic
    (B : (IsKilling.rootSystem a).RootPositiveForm ℤ) (α : a.root)
    (hmax : ∀ β, B.rootLength β ≤ B.rootLength α)
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ β, φ β ≠ 0)
    (he : ∀ β : a.root, φ β sl2E ∈ weightSpace L (β.1 : a → ℝ))
    (hτ : ∀ β X, φ β (sl2NegativeTranspose X) = ϑ (φ β X))
    (X : fixedLieSubalgebra ϑ) :
    let Z := normalizedRootGenerator (φ α)
    ⁅Z, ⁅Z, ⁅Z, (X : L)⁆⁆⁆ = -⁅Z, (X : L)⁆ := by
  let P := IsKilling.rootSystem a
  let z (j : a.root) := normalizedRootGenerator (φ j)
  let Z := z α
  let T := LieAlgebra.ad ℝ L Z
  let S := T.comp (T.comp T) + T
  have hS (v : L) : S v = T (T (T v)) + T v := rfl
  have hz : T Z = 0 := lie_self _
  have hgen (j : a.root) : T (z j) = 0 ∨ T (T (z j)) = -z j := by
    by_cases hpos : P.root j = P.root α
    · have heq := P.root.injective hpos
      exact Or.inl (heq.symm ▸ hz)
    by_cases hneg : P.root j = -P.root α
    · rw [P.root_eq_neg_iff.mp hneg]
      rcases normalizedRootGenerator_opposite_eq_or_eq_neg a ϑ ha α φ hφ he hτ with heq | heq
      · change z (P.reflectionPerm α α) = Z at heq
        rw [heq]
        exact Or.inl hz
      · change z (P.reflectionPerm α α) = -Z at heq
        rw [heq, map_neg, hz, neg_zero]
        exact Or.inl rfl
    by_cases horth : P.root j (IsKilling.coroot α.1) = 0
    · have hs := isStronglyOrthogonal_of_rootLength_max_in_subspace a B ⊤ α j
        (fun l _ ↦ hmax l) Submodule.mem_top Submodule.mem_top horth
      exact Or.inl (normalizedRootGenerator_lie_eq_zero_of_stronglyOrthogonal a ϑ ha α j
        hs (φ α) (φ j) (hφ j) (he α) (he j) (hτ α) (hτ j)).1
    · exact Or.inr (compact_root_adjoint_sq_of_maximal_in_subspace a B ⊤ α j
        (fun l _ ↦ hmax l) Submodule.mem_top Submodule.mem_top hpos hneg horth
        ϑ ha φ hφ he hτ)
  have hker : Submodule.span ℝ (Set.range z) ≤ S.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change S (z j) = 0
    rcases hgen j with h0 | h2
    · simp only [hS, h0, map_zero, add_zero]
    · rw [hS, h2, map_neg, neg_add_cancel]
  let : HasCentralRadical ℝ L := hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  have hspan : Submodule.span ℝ (Set.range z) = (fixedLieSubalgebra ϑ).toSubmodule :=
    span_normalizedRootGenerators_eq_fixed a ϑ ha φ hφ he hτ
  have hX : S (X : L) = 0 := hker (hspan.symm ▸ X.property)
  exact eq_neg_of_add_eq_zero_left hX

end Langlands.RealCoveringGroups

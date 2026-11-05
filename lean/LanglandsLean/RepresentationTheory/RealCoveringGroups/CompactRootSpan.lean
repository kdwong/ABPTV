import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanDecomposition
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootHomomorphisms

/-!
# The span of the normalized compact root generators

Apply the sum of the identity and the Cartan involution to the generalized
root spaces. It kills the zero space and sends each nonzero root line to the
line of its normalized compact generator.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

/-- The normalized compact generators span the fixed Lie subalgebra of a
split Cartan involution on a reductive real Lie algebra.

Blueprint: unitary_shimura.compact_rotation_generation
-/
theorem span_normalizedRootGenerators_eq_fixed
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L] (a : LieSubalgebra ℝ L)
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (φ : a.root → (SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L))
    (hφ : ∀ α, φ α ≠ 0)
    (hE : ∀ α : a.root, φ α sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = ϑ (φ α X)) :
    Submodule.span ℝ (Set.range fun α ↦ normalizedRootGenerator (φ α)) =
      (fixedLieSubalgebra ϑ).toSubmodule := by
  let S := Submodule.span ℝ (Set.range fun α ↦ normalizedRootGenerator (φ α))
  let P : L →ₗ[ℝ] L := LinearMap.id + ϑ.toLinearMap
  have hPE (α : a.root) : P (φ α sl2E) = normalizedRootGenerator (φ α) := by
    have hneg : ϑ (φ α sl2E) = -(φ α sl2F) := by
      simpa only [sl2NegativeTranspose_E, map_neg] using (hτ α sl2E).symm
    change φ α sl2E + ϑ (φ α sl2E) = _
    rw [hneg, normalizedRootGenerator_eq, sub_eq_add_neg]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨α, rfl⟩
    change normalizedRootGenerator (φ α) ∈ fixedLieSubalgebra ϑ
    exact (mem_fixedLieSubalgebra _ _).mpr (by
      simpa only [sl2NegativeTranspose_compactGenerator, normalizedRootGenerator] using
        (hτ α sl2CompactGenerator).symm)
  · have htop : ⊤ ≤ S.comap P := by
      rw [← LieSubmodule.top_toSubmodule (L := a), ← iSup_genWeightSpace_eq_top' ℝ a L,
        LieSubmodule.iSup_toSubmodule]
      refine iSup_le fun α x hx ↦ ?_
      change P x ∈ S
      change x ∈ rootSpace a (α : a → ℝ) at hx
      by_cases hα : (α : a → ℝ) = 0
      · rw [hα, rootSpace_zero_eq] at hx
        have hx' : x ∈ a := hx
        change x + ϑ x ∈ S
        rw [ha ⟨x, hx'⟩, add_neg_cancel]
        exact S.zero_mem
      · let r : a.root := ⟨α, by simpa only [LieSubalgebra.root, Finset.mem_filter,
          Finset.mem_univ, true_and] using (show α.IsNonZero from hα)⟩
        let v : rootSpace a (α : a → ℝ) := ⟨φ r sl2E, weightSpace_le_genWeightSpace L _ (hE r)⟩
        have hv : v ≠ 0 := by
          intro hv₀
          have he : φ r sl2E = 0 := congrArg Subtype.val hv₀
          have hf : φ r sl2F = 0 := by
            simpa only [sl2NegativeTranspose_E, map_neg, he, map_zero, neg_eq_zero] using hτ r sl2E
          exact normalizedRootGenerator_ne_zero (φ r) (hφ r)
            (by rw [normalizedRootGenerator_eq, he, hf, sub_self])
        have hdim : Module.finrank ℝ (rootSpace a (α : a → ℝ)) = 1 :=
          (finrank_rootSpace_and_le_derivedSeries_of_hasCentralRadical
            a (α : a → ℝ) hα α.genWeightSpace_ne_bot).1
        obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hdim ⟨x, hx⟩
        have hx' : c • φ r sl2E = x := congrArg Subtype.val hc
        rw [← hx', map_smul, hPE]
        exact S.smul_mem c (Submodule.subset_span ⟨r, rfl⟩)
    intro x hx
    have hxfix : ϑ x = x := (mem_fixedLieSubalgebra ϑ x).mp hx
    have hPx : P x ∈ S := htop (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ L))
    change x ∈ S
    have h : (1 / 2 : ℝ) • P x = x := by
      change (1 / 2 : ℝ) • (x + ϑ x) = x
      rw [hxfix, ← two_smul ℝ x, smul_smul]
      norm_num
    exact h ▸ S.smul_mem _ hPx

end Langlands.RealCoveringGroups

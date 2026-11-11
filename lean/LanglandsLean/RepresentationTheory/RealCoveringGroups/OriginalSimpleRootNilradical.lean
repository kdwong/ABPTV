import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootGeometry
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Tactic

/-!
# The original simple-root generator preserves the other positive roots

The existing sum of the original positive generalized root spaces, with
the selected simple root removed, is stable under both actual root
vectors. A nonzero shifted bracket makes its actual shifted functional
an original root. The original simple-root positivity theorem then
places the bracket in that same sum. Their difference is the original
normalized compact generator.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The original Cartan intertwining sends the actual original upper
root vector to the opposite true weight space for the same Cartan.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_normalizedRootHom_lower_weight
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (a : LieSubalgebra ℝ L) (ϑ : L ≃ₗ⁅ℝ⁆ L)
    (ha : ∀ X : a, ϑ (X : L) = -(X : L))
    (χ : a → ℝ) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hE : φ sl2E ∈ weightSpace L χ)
    (hτ : ∀ X, φ (sl2NegativeTranspose X) = ϑ (φ X)) :
    φ sl2F ∈ weightSpace L (-χ) := by
  have hF : φ sl2F = -ϑ (φ sl2E) := by
    have h := hτ sl2E
    rw [sl2NegativeTranspose_E, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  apply (mem_weightSpace (M := L) _ _).mpr
  intro X
  have he := (mem_weightSpace (M := L) _ _).mp hE X
  change ⁅(X : L), φ sl2E⁆ = χ X • φ sl2E at he
  change ⁅(X : L), φ sl2F⁆ = (-χ) X • φ sl2F
  calc
    _ = -ϑ ⁅-(X : L), φ sl2E⁆ := by
      rw [hF, lie_neg, ϑ.map_lie, map_neg, ha, neg_neg]
    _ = -ϑ ((-χ X) • φ sl2E) := by rw [neg_lie, he, neg_smul]
    _ = _ := by rw [map_smul, hF, smul_neg]; rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7000000 in
/-- The actual original compact generator for an intrinsic original
simple positive root preserves the existing sum of all the other
original positive root spaces. Positivity of shifted roots is derived.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_simple_root_generator_preserves_other_positive_root_sum
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ X : a, ϑ (X : L) = -(X : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ α, φ α ≠ 0) (hH : ∀ α, φ α sl2H ∈ a)
    (hE : ∀ α, φ α sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = ϑ (φ α X))
    (H₀ : a) (hreg : ∀ α : a.root, α.1 H₀ ≠ 0)
    (α : a.root)
    (hSimple : IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H₀} α) :
    let S : Submodule ℝ L := ⨆ β : {β : a.root // 0 < β.1 H₀ ∧ β ≠ α},
      (rootSpace a (β.1.1 : a → ℝ)).toSubmodule
    ∀ X ∈ S, ⁅normalizedRootGenerator (φ α), X⁆ ∈ S := by
  classical
  dsimp only
  let S : Submodule ℝ L := ⨆ β : {β : a.root // 0 < β.1 H₀ ∧ β ≠ α},
    (rootSpace a (β.1.1 : a → ℝ)).toSubmodule
  obtain ⟨Δ, hΔ, _, hshift⟩ := exists_original_simple_roots_halfSum_and_strings
    a ϑ ha φ hφ hH hE hτ H₀ hreg
  have hαΔ : α ∈ Δ := (hΔ α).mpr hSimple
  have hαpos : 0 < α.1 H₀ := hSimple.1
  have hEroot : φ α sl2E ∈ rootSpace a (α.1 : a → ℝ) :=
    weightSpace_le_genWeightSpace L _ (hE α)
  have hFroot : φ α sl2F ∈ rootSpace a (-(α.1 : a → ℝ)) :=
    weightSpace_le_genWeightSpace L _
      (original_normalizedRootHom_lower_weight a ϑ ha (α.1 : a → ℝ)
        (φ α) (hE α) (hτ α))
  have hupper (β : {β : a.root // 0 < β.1 H₀ ∧ β ≠ α})
      (X : L) (hX : X ∈ rootSpace a (β.1.1 : a → ℝ)) :
      ⁅φ α sl2E, X⁆ ∈ S := by
    by_cases hz : ⁅φ α sl2E, X⁆ = 0
    · rw [hz]
      exact S.zero_mem
    let χ : a → ℝ := (α.1 : a → ℝ) + (β.1.1 : a → ℝ)
    have hχ : χ ≠ 0 := by
      intro h
      have hv := congrFun h H₀
      change α.1 H₀ + β.1.1 H₀ = 0 at hv
      linarith [β.property.1]
    have hbr : ⁅φ α sl2E, X⁆ ∈ rootSpace a χ :=
      lie_mem_genWeightSpace_of_mem_genWeightSpace hEroot hX
    have hχspace : rootSpace a χ ≠ ⊥ := by
      intro h
      exact hz (by simpa only [h, LieSubmodule.mem_bot] using hbr)
    let γ : a.root := ⟨⟨χ, hχspace⟩, by
      simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]
        using (show (⟨χ, hχspace⟩ : Weight ℝ a L).IsNonZero from hχ)⟩
    have hγ : (γ.1 : a →ₗ[ℝ] ℝ) =
        (β.1.1 : a →ₗ[ℝ] ℝ) + (α.1 : a →ₗ[ℝ] ℝ) := by
      ext Y
      change α.1 Y + β.1.1 Y = β.1.1 Y + α.1 Y
      ring
    have hγpos := (hshift α hαΔ β.1 γ β.property.1 β.property.2).1 hγ
    have hle : (rootSpace a (γ.1 : a → ℝ)).toSubmodule ≤ S :=
      le_iSup_of_le (⟨γ, hγpos⟩ : {β : a.root // 0 < β.1 H₀ ∧ β ≠ α}) le_rfl
    exact hle hbr
  have hlower (β : {β : a.root // 0 < β.1 H₀ ∧ β ≠ α})
      (X : L) (hX : X ∈ rootSpace a (β.1.1 : a → ℝ)) :
      ⁅φ α sl2F, X⁆ ∈ S := by
    by_cases hz : ⁅φ α sl2F, X⁆ = 0
    · rw [hz]
      exact S.zero_mem
    let χ : a → ℝ := -(α.1 : a → ℝ) + (β.1.1 : a → ℝ)
    have hχ : χ ≠ 0 := by
      intro h
      apply β.property.2
      apply Subtype.ext
      apply Weight.ext
      intro Y
      have hv := congrFun h Y
      change -α.1 Y + β.1.1 Y = 0 at hv
      change β.1.1 Y = α.1 Y
      linarith
    have hbr : ⁅φ α sl2F, X⁆ ∈ rootSpace a χ :=
      lie_mem_genWeightSpace_of_mem_genWeightSpace hFroot hX
    have hχspace : rootSpace a χ ≠ ⊥ := by
      intro h
      exact hz (by simpa only [h, LieSubmodule.mem_bot] using hbr)
    let γ : a.root := ⟨⟨χ, hχspace⟩, by
      simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]
        using (show (⟨χ, hχspace⟩ : Weight ℝ a L).IsNonZero from hχ)⟩
    have hγ : (γ.1 : a →ₗ[ℝ] ℝ) =
        (β.1.1 : a →ₗ[ℝ] ℝ) - (α.1 : a →ₗ[ℝ] ℝ) := by
      ext Y
      change -α.1 Y + β.1.1 Y = β.1.1 Y - α.1 Y
      ring
    have hγpos := (hshift α hαΔ β.1 γ β.property.1 β.property.2).2 hγ
    have hle : (rootSpace a (γ.1 : a → ℝ)).toSubmodule ≤ S :=
      le_iSup_of_le (⟨γ, hγpos⟩ : {β : a.root // 0 < β.1 H₀ ∧ β ≠ α}) le_rfl
    exact hle hbr
  have hSupper : S ≤ S.comap (LieAlgebra.ad ℝ L (φ α sl2E)) := by
    refine iSup_le fun β ↦ ?_
    intro X hX
    exact hupper β X hX
  have hSlower : S ≤ S.comap (LieAlgebra.ad ℝ L (φ α sl2F)) := by
    refine iSup_le fun β ↦ ?_
    intro X hX
    exact hlower β X hX
  intro X hX
  rw [normalizedRootGenerator_eq, sub_lie]
  exact S.sub_mem (hSupper hX) (hSlower hX)

end Langlands.RealCoveringGroups

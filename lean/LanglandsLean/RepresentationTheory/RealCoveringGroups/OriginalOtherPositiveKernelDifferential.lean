import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootRotationSubspace
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedInducingDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRootRotationDifferentiation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.VectorCharacterRootDifferential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The actual original kernel vanishes in all other positive-root directions

The original Borel inclusion image supplies actual original Borel tangent
preimages. Its original additive logarithm differential annihilates
brackets and hence every actual nonzero generalized root direction.
Original normalized left differentials vanish on the actual positive
root sum. The actual simple-root rotation preserves the sum with its own
root removed, so every original right derivative in that sum vanishes
pointwise on the actual rotation curve, and its kernel integral is zero.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra LieModule MeasureTheory
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance originalOtherPositiveFiniteDimensional
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group G] [TopologicalSpace G] [ChartedSpace H G] :
    FiniteDimensional ℝ (GroupLieAlgebra I G) := by
  change FiniteDimensional ℝ E
  infer_instance

local instance originalOtherPositiveRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7500000 in
/-- The other positive-root differential vanishes under every scalar
weight, since it vanishes pointwise on the original rotation orbit.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_principalSeries_weightedKernel_other_positive_eq_zero
    {E H EB HB EK HK G A M D : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [FiniteDimensional ℝ EB] [TopologicalSpace HB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (B K : Subgroup G) (IB : ModelWithCorners ℝ EB HB) (IK : ModelWithCorners ℝ EK HK)
    [ChartedSpace HB B] [LieGroup IB ∞ B] [BoundarylessManifold IB B]
    [ChartedSpace HK K] [LieGroup IK ∞ K]
    (hB : ContMDiff IB I ∞ (B.subtype : B → G))
    (hK : ContMDiff IK I ∞ (K.subtype : K → G))
    (R : G →* Dˣ) (hR : ContMDiff I 𝓘(ℝ, D) ∞ R) (hRi : Function.Injective R)
    [HasCentralRadical ℝ (GroupLieAlgebra I G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra I G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra I G)]
    (ϑ : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (ha : ∀ X : a, ϑ (X : GroupLieAlgebra I G) = -(X : GroupLieAlgebra I G))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (hφ : ∀ α, φ α ≠ 0) (hH : ∀ α, φ α sl2H ∈ a)
    (hE : ∀ α, φ α sl2E ∈ weightSpace (GroupLieAlgebra I G) (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = ϑ (φ α X))
    (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := IB) (J := I) B.subtype).toLinearMap.range = a.toSubmodule ⊔
        (⨆ β : {β : a.root // 0 < β.1 H₀},
          (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
    (m : B →* M) (logA : B →* Multiplicative A)
    (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (α : a.root)
    (hSimple : IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H₀} α)
    (r : ℝ → K)
    (hr : IsNormalizedRootRotation (IG := I) (IK := IK) K.subtype (φ α) r) :
    let S : Submodule ℝ (GroupLieAlgebra I G) :=
      ⨆ β : {β : a.root // 0 < β.1 H₀ ∧ β ≠ α},
        (rootSpace a (β.1.1 : a → ℝ)).toSubmodule
    let P := normalizedPrincipalSeries I B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    let d := normalizedPrincipalSeriesLieAction I B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    ∀ (w : ℝ → ℂ) (X : GroupLieAlgebra I G), X ∈ S → ∀ f : P.toSubmodule,
      (∫ t in (0 : ℝ)..Real.pi, w t *
        (d (1 ⊗ₜ[ℝ] X) f).val.val (r t : G)) = 0 := by
  classical
  dsimp only
  let S : Submodule ℝ (GroupLieAlgebra I G) :=
    ⨆ β : {β : a.root // 0 < β.1 H₀ ∧ β ≠ α},
      (rootSpace a (β.1.1 : a → ℝ)).toSubmodule
  let N : Submodule ℝ (GroupLieAlgebra I G) :=
    ⨆ β : {β : a.root // 0 < β.1 H₀},
      (rootSpace a (β.1.1 : a → ℝ)).toSubmodule
  let P := normalizedPrincipalSeries I B K m logA
    (Representation.trivial ℂ M ℂ) roots ν
  let d := normalizedPrincipalSeriesLieAction I B K m logA
    (Representation.trivial ℂ M ℂ) roots ν
  let j := LieGroups.homLieHom (I := IB) (J := I) B.subtype hB
  let Dlog : GroupLieAlgebra IB B →ₗ[ℝ] A :=
    (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1).toLinearMap
  let : Finite B.subtype.ker := by
    rw [Subgroup.ker_subtype]
    infer_instance
  have hj : Function.Injective j := injective_mfderiv_of_finite_ker B.subtype hB
  have hja : j.toLinearMap.range = a.toSubmodule ⊔ N := hBimage
  have hN : N ≤ j.toLinearMap.range := by
    rw [hja]
    exact le_sup_right
  have hHmem : (H₀ : GroupLieAlgebra I G) ∈ j.toLinearMap.range := by
    rw [hja]
    exact (le_sup_left : a.toSubmodule ≤ a.toSubmodule ⊔ N) H₀.property
  obtain ⟨Y₀, hY₀⟩ := hHmem
  let RB := R.comp B.subtype
  have hRB : ContMDiff IB 𝓘(ℝ, D) ∞ RB := hR.comp hB
  have hRBi : Function.Injective RB := hRi.comp Subtype.val_injective
  let : Finite RB.ker := by
    rw [MonoidHom.ker_eq_bot RB hRBi]
    infer_instance
  have hRBd : Function.Injective (LieGroups.homLieDifferential
      (I := IB) (J := 𝓘(ℝ, D)) RB) := injective_mfderiv_of_finite_ker RB hRB
  have hDlog (Y Z : GroupLieAlgebra IB B) : Dlog ⁅Y, Z⁆ = 0 :=
    vectorCharacter_mfderiv_lie_eq_zero IB RB hRB hRBd logA hlog Y Z
  have hlogroot (β : a.root) (Y : GroupLieAlgebra IB B)
      (hY : j Y ∈ rootSpace a (β.1 : a → ℝ)) : Dlog Y = 0 :=
    linearCharacter_eq_zero_of_ambient_rootSpace Dlog hDlog j hj a H₀ Y₀ hY₀
      (β.1 : a → ℝ) (hreg β) Y hY
  intro w X hX f
  let L : G → GroupLieAlgebra I G →L[ℝ] ℂ := fun g ↦
    mfderiv I 𝓘(ℝ, ℂ) (fun h : G ↦ f.val.val (h * g)) 1
  have hleft (g : G) (Y : GroupLieAlgebra I G) (hY : Y ∈ S) : L g Y = 0 := by
    have hker : S ≤ (L g).toLinearMap.ker := by
      refine iSup_le fun β ↦ ?_
      intro Z hZ
      have hZN : Z ∈ N := by
        exact (le_iSup_of_le
          (⟨β.1, β.property.1⟩ : {β : a.root // 0 < β.1 H₀}) le_rfl :
            (rootSpace a (β.1.1 : a → ℝ)).toSubmodule ≤ N) hZ
      obtain ⟨YB, hYB⟩ := hN hZN
      change j YB = Z at hYB
      have hYroot : j YB ∈ rootSpace a (β.1.1 : a → ℝ) := hYB.symm ▸ hZ
      have hz := hlogroot β.1 YB hYroot
      have hd := original_normalizedInducing_left_differential I B K IB hB m logA hlog
        roots ν f YB g
      change L g (j YB) =
        (ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ γ ∈ roots, γ))
          (Dlog YB) * f.val.val g at hd
      rw [hYB, hz, map_zero, zero_mul] at hd
      exact hd
    exact hker hY
  have hpres := original_simple_rootRotation_preserves_other_positive_root_sum
    I K IK hK R hR hRi a ϑ ha φ hφ hH hE hτ H₀ hreg α hSimple r hr
  have hpoint (t : ℝ) : (d (1 ⊗ₜ[ℝ] X) f).val.val (r t : G) = 0 := by
    let f' : (smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype
        (normalizedInducingRepresentation m logA (Representation.trivial ℂ M ℂ)
          roots ν)).toSubmodule := f
    have heval := differentiatedInducedAction_tmul_apply (I := I) K.subtype B.subtype
      (normalizedInducingRepresentation m logA (Representation.trivial ℂ M ℂ) roots ν)
        (1 : ℂ) X f' (r t : G)
    change (d (1 ⊗ₜ[ℝ] X) f).val.val (r t : G) =
      (1 : ℂ) • rightTranslationDerivative I X f.val.val (r t : G) at heval
    rw [one_smul,
      rightTranslationDerivative_eq_left_differential_adjoint I f.val.val f.property.1]
      at heval
    exact heval.trans (hleft (r t : G) _ (hpres X hX t))
  change (∫ t in (0 : ℝ)..Real.pi, w t *
    (d (1 ⊗ₜ[ℝ] X) f).val.val (r t : G)) = 0
  simp only [hpoint, mul_zero, intervalIntegral.integral_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- For every original parameter and every even nonnegative exponent,
the actual original simple-root kernel integral of the original Lie action
vanishes on all the other original positive-root directions. Actual
character vanishing and original rotation preservation are derived.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_principalSeries_evenSineKernel_other_positive_eq_zero
    {E H EB HB EK HK G A M D : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [FiniteDimensional ℝ EB] [TopologicalSpace HB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (B K : Subgroup G) (IB : ModelWithCorners ℝ EB HB) (IK : ModelWithCorners ℝ EK HK)
    [ChartedSpace HB B] [LieGroup IB ∞ B] [BoundarylessManifold IB B]
    [ChartedSpace HK K] [LieGroup IK ∞ K]
    (hB : ContMDiff IB I ∞ (B.subtype : B → G))
    (hK : ContMDiff IK I ∞ (K.subtype : K → G))
    (R : G →* Dˣ) (hR : ContMDiff I 𝓘(ℝ, D) ∞ R) (hRi : Function.Injective R)
    [HasCentralRadical ℝ (GroupLieAlgebra I G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra I G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra I G)]
    (ϑ : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (ha : ∀ X : a, ϑ (X : GroupLieAlgebra I G) = -(X : GroupLieAlgebra I G))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (hφ : ∀ α, φ α ≠ 0) (hH : ∀ α, φ α sl2H ∈ a)
    (hE : ∀ α, φ α sl2E ∈ weightSpace (GroupLieAlgebra I G) (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = ϑ (φ α X))
    (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := IB) (J := I) B.subtype).toLinearMap.range = a.toSubmodule ⊔
        (⨆ β : {β : a.root // 0 < β.1 H₀},
          (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
    (m : B →* M) (logA : B →* Multiplicative A)
    (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (α : a.root)
    (hSimple : IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H₀} α)
    (r : ℝ → K)
    (hr : IsNormalizedRootRotation (IG := I) (IK := IK) K.subtype (φ α) r) :
    let S : Submodule ℝ (GroupLieAlgebra I G) :=
      ⨆ β : {β : a.root // 0 < β.1 H₀ ∧ β ≠ α},
        (rootSpace a (β.1.1 : a → ℝ)).toSubmodule
    let P := normalizedPrincipalSeries I B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    let d := normalizedPrincipalSeriesLieAction I B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    ∀ (n : ℕ) (X : GroupLieAlgebra I G), X ∈ S → ∀ f : P.toSubmodule,
      (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
        (d (1 ⊗ₜ[ℝ] X) f).val.val (r t : G)) = 0 := by
  intro S P d n X hX f
  exact original_principalSeries_weightedKernel_other_positive_eq_zero
    I B K IB IK hB hK R hR hRi a ϑ ha φ hφ hH hE hτ H₀ hreg hBimage m logA hlog
    roots ν α hSimple r hr (fun t ↦ (Real.sin t : ℂ) ^ (2 * n)) X hX f

end Langlands.RealCoveringGroups

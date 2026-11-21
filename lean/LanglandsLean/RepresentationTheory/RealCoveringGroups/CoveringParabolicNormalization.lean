import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringModularCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedParabolicInducingAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import Mathlib.LinearAlgebra.Trace

/-! # Infinitesimal parabolic normalization on the covering group -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance coveringParabolicNormalizationRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- The infinitesimal half-modular normalization identity is preserved by
a smooth central double covering.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem two_re_halfModularCharacter_differential_eq_trace_ad_of_doubleCover
    {P P' V V' : Type*}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [LocallyCompactSpace P]
    [T2Space P] [SecondCountableTopology P]
    [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P'] [LocallyCompactSpace P']
    [T2Space P'] [SecondCountableTopology P']
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [CompleteSpace V'] [FiniteDimensional ℝ V']
    [ChartedSpace V P] [LieGroup 𝓘(ℝ, V) ∞ P]
    [ChartedSpace V' P'] [LieGroup 𝓘(ℝ, V') ∞ P']
    (C : RealCoveringGroup.AlgebraicDoubleCover P P')
    (hC : IsCoveringMap (C.proj : P' → P))
    (hd : IsLocalDiffeomorph 𝓘(ℝ, V') 𝓘(ℝ, V) ∞ (C.proj : P' → P))
    (htrace : ∀ Y : GroupLieAlgebra 𝓘(ℝ, V) P,
      2 * (scalarCharacterLieDifferential (halfModularCharacter : P →* ℂˣ)
        (contMDiff_halfModularCharacter (I := 𝓘(ℝ, V))) Y).re =
      LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ Y))
    (X : GroupLieAlgebra 𝓘(ℝ, V') P') :
    2 * (scalarCharacterLieDifferential (halfModularCharacter : P' →* ℂˣ)
      (contMDiff_halfModularCharacter (I := 𝓘(ℝ, V'))) X).re =
    LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ X) := by
  obtain ⟨d, _, hdiff, _, _⟩ := exists_real_complex_lieEquiv_of_localDiffeomorph
    𝓘(ℝ, V') 𝓘(ℝ, V) C.proj hd
  have hc := LieGroups.homLieDifferential_comp (I := 𝓘(ℝ, V'))
    (J := 𝓘(ℝ, V)) (L := 𝓘(ℝ, ℂ)) C.proj
    (halfModularCharacter : P →* ℂˣ) hd.contMDiff
    (contMDiff_halfModularCharacter (I := 𝓘(ℝ, V)))
  rw [halfModularCharacter_comp_doubleCover C hC] at hc
  have hχ : scalarCharacterLieDifferential (halfModularCharacter : P' →* ℂˣ)
      (contMDiff_halfModularCharacter (I := 𝓘(ℝ, V'))) X =
      scalarCharacterLieDifferential (halfModularCharacter : P →* ℂˣ)
        (contMDiff_halfModularCharacter (I := 𝓘(ℝ, V))) (d X) := by
    rw [hdiff]
    exact congrArg (LieGroups.unitsLieAlgebraEquiv (A := ℂ)) (DFunLike.congr_fun hc X)
  rw [hχ, htrace, ← LieAlgebra.conj_ad_apply, LinearMap.trace_conj']

local instance coveringParabolicSubgroupSecondCountable
    {G : Type*} [Group G] [TopologicalSpace G] [SecondCountableTopology G]
    (H : Subgroup G) : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology (H : Set G))

set_option backward.isDefEq.respectTransparency false in
/-- The infinitesimal normalization identity pulls back to the inverse
image of the parabolic with its lifted Lie structure.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem two_re_halfModularCharacter_differential_eq_trace_ad_coverPreimage
    {G E V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G] [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] [SecondCountableTopology E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hC : IsCoveringMap (C.proj : E → G)) (P : Subgroup G)
    [ChartedSpace V P] [LieGroup 𝓘(ℝ, V) ∞ P] [LocallyCompactSpace P]
    (htrace : ∀ Y : GroupLieAlgebra 𝓘(ℝ, V) P,
      2 * (scalarCharacterLieDifferential (halfModularCharacter : P →* ℂˣ)
        (contMDiff_halfModularCharacter (I := 𝓘(ℝ, V))) Y).re =
      LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ Y)) :
    letI := coverPreimageChartedSpace (V := V) C P hC
    letI : LieGroup 𝓘(ℝ, V) ∞ (C.preimage P) := coverPreimage_lieGroup C P hC
    letI : LocallyCompactSpace (C.preimage P) := ChartedSpace.locallyCompactSpace V (C.preimage P)
    ∀ X : GroupLieAlgebra 𝓘(ℝ, V) (C.preimage P),
      2 * (scalarCharacterLieDifferential (halfModularCharacter : C.preimage P →* ℂˣ)
        (contMDiff_halfModularCharacter (I := 𝓘(ℝ, V))) X).re =
      LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ X) := by
  let : ChartedSpace V (C.preimage P) := coverPreimageChartedSpace (V := V) C P hC
  let : LieGroup 𝓘(ℝ, V) ∞ (C.preimage P) := coverPreimage_lieGroup C P hC
  let : LocallyCompactSpace (C.preimage P) := ChartedSpace.locallyCompactSpace V (C.preimage P)
  intro X
  exact two_re_halfModularCharacter_differential_eq_trace_ad_of_doubleCover (preimageCover C P)
    (preimage_proj_isCoveringMap C P hC) (coverPreimage_proj_isLocalDiffeomorph C P hC) htrace X

end Langlands.RealCoveringGroups

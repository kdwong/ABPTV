import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieRegularity

open scoped ContDiff Manifold

section

variable {𝕜 E H G : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

example : (inferInstance : ENat.LEInfty (minSmoothness 𝕜 3)) =
    (⟨ENat.LEInfty.minSmoothness_le_infty⟩ : ENat.LEInfty (minSmoothness 𝕜 3)) := rfl

example : (inferInstance : LieGroup I (minSmoothness 𝕜 3) G) =
    (LieGroup.of_le (n := ∞) ENat.LEInfty.minSmoothness_le_infty :
      LieGroup I (minSmoothness 𝕜 3) G) := rfl

end

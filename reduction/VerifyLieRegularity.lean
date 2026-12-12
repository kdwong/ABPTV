import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieRegularity

open scoped ContDiff Manifold

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
variable {n : ℕ∞ω} [ENat.LEInfty n]

/-- Equality of the replacement proof with the original proof at every admissible order. -/
example :
    (show minSmoothness 𝕜 n ≤ ∞ from by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out) =
      ENat.LEInfty.minSmoothness_le_infty := rfl

example : (⟨by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out⟩ : ENat.LEInfty (minSmoothness 𝕜 n)) =
  ⟨ENat.LEInfty.minSmoothness_le_infty⟩ := rfl

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [Group G]
  [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

example :
    (LieGroup.of_le (n := ∞) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out) : LieGroup I (minSmoothness 𝕜 n) G) =
    LieGroup.of_le (n := ∞) ENat.LEInfty.minSmoothness_le_infty := rfl

#print axioms ENat.LEInfty.minSmoothness_le_infty

end

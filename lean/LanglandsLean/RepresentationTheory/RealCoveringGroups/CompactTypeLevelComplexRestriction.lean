import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactTypeLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSelectedProductUnitarity

/-! # Restriction of scalars for the compact type level bound -/

noncomputable section

open LieAlgebra Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

/-- Smoothness and the level bound are preserved when a compatible real module
structure on the complex representation space is replaced by restriction of scalars. -/
theorem smooth_level_with_complex_restriction
    {E K W J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group K] [TopologicalSpace K] [ChartedSpace E K]
    [AddCommGroup W] [Module ℂ W] [m : Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hW : Module.Finite ℂ W) (ρ : Representation ℂ K W)
    (Z : J → GroupLieAlgebra 𝓘(ℝ, E) K)
    (hs : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E)) hW ρ)
    (hl : HasRepresentationLevelAtMost hW ρ hs Z (1 / 2)) :
    letI := complexModuleReal W
    letI := complexModuleScalarTower W
    ∃ hs' : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E)) hW ρ,
      HasRepresentationLevelAtMost hW ρ hs' Z (1 / 2) := by
  have hm : m = complexModuleReal W := by
    apply Module.ext'
    intro r x
    change r • x = (algebraMap ℝ ℂ r) • x
    calc
      r • x = r • ((1 : ℂ) • x) := by rw [one_smul]
      _ = (r • (1 : ℂ)) • x := (smul_assoc r (1 : ℂ) x).symm
      _ = (algebraMap ℝ ℂ r) • x := by rw [Algebra.smul_def, mul_one]
  subst m
  exact ⟨hs, hl⟩

end Langlands.RealCoveringGroups

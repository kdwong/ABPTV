import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupInductionRestriction
import LieGroups.HomomorphismLieAlgebra

/-! # Differential of the positive inducing kernel -/

noncomputable section

open LieGroups
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- The kernel of the Borel retraction to its discrete compact Cartan
inherits the Lie structure of an open subgroup. Its composite inclusion
into the original group has the same differential image as the Borel.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem inducingCartanKernel_inclusion_smooth_and_differential_range
    {E F G C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup (Chart E) ∞ G]
    [Group C] [TopologicalSpace C] [DiscreteTopology C]
    (B : Subgroup G) [ChartedSpace F B] [LieGroup (Chart F) ∞ B]
    (hB : ContMDiff (Chart F) (Chart E) ∞ B.subtype)
    (m : B →* C) (hm : Continuous m) :
    letI : Fact (IsOpen (m.ker : Set B)) := ⟨(isOpen_discrete {1}).preimage hm⟩
    letI : ChartedSpace F m.ker := openSubgroupChartedSpace m.ker
    letI : LieGroup (Chart F) ∞ m.ker := openSubgroupLieGroup (Chart F) m.ker
    let u := B.subtype.comp m.ker.subtype
    ∃ hu : ContMDiff (Chart F) (Chart E) ∞ u,
      (homLieHom u hu).toLinearMap.range = (homLieHom B.subtype hB).toLinearMap.range := by
  dsimp only
  let : Fact (IsOpen (m.ker : Set B)) := ⟨(isOpen_discrete {1}).preimage hm⟩
  let : ChartedSpace F m.ker := openSubgroupChartedSpace m.ker
  let : LieGroup (Chart F) ∞ m.ker := openSubgroupLieGroup (Chart F) m.ker
  let O : TopologicalSpace.Opens B := ⟨(m.ker : Set B), Fact.out⟩
  have hi : ContMDiff (Chart F) (Chart F) ∞ (m.ker.subtype : m.ker → B) :=
    contMDiff_subtype_val (U := O)
  refine ⟨hB.comp hi, ?_⟩
  rw [homLieHom_comp m.ker.subtype B.subtype hi hB]
  let dk := homLieHom m.ker.subtype hi
  let dB := homLieHom B.subtype hB
  have hd : Function.Surjective dk := (bijective_homLieDifferential_openSubgroup (Chart F) m.ker).2
  change (dB.comp dk).toLinearMap.range = dB.toLinearMap.range
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨dk x, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := hd x
    exact ⟨z, rfl⟩

end Langlands.RealCoveringGroups

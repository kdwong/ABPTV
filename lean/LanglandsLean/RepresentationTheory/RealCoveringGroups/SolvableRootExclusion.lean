import LanglandsLean.RepresentationTheory.RealCoveringGroups.BorelLieComparison
import LieGroups.HomomorphismLieAlgebra

/-!
# Opposite root spaces and solvable differential images

The two original root spaces would place both nilpotent rank-one generators
in the original solvable differential image. Its Lie-subalgebra property
places their bracket there as well, contradicting the rank-one exclusion.
-/

noncomputable section

open LieAlgebra
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "S₂" => RealCoveringGroup.RealSL 2
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The original differential image of a solvable group cannot contain
both opposite root spaces associated with a nontrivial integrated
rank-one homomorphism.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem not_opposite_rootSpaces_le_solvable_differential_range
    {EB HB B EG HG G : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB] [TopologicalSpace HB]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [TopologicalSpace HG]
    {IB : ModelWithCorners ℝ EB HB} {IG : ModelWithCorners ℝ EG HG}
    [Group B] [TopologicalSpace B] [ChartedSpace HB B] [LieGroup IB ∞ B]
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [BoundarylessManifold IB B] [BoundarylessManifold IG G]
    [T2Space B] [T2Space G] [Group.IsSolvable B]
    [ENat.LEInfty (minSmoothness ℝ 3)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [a.IsCartanSubalgebra] (χ : a → ℝ)
    (f : S₂ →* G) (hf : ContMDiff I₂ IG ∞ f) (hfn : f ≠ 1)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (hφ : ∀ X : GroupLieAlgebra I₂ S₂,
      LieGroups.homLieDifferential (I := I₂) (J := IG) f X = φ (sl2TangentLieEquiv X))
    (hE : φ sl2E ∈ rootSpace a χ) (hF : φ sl2F ∈ rootSpace a (-χ))
    (i : B →* G) (hi : ContMDiff IB IG ∞ i) :
    let V := (LieGroups.homLieDifferential (I := IB) (J := IG) i).toLinearMap.range
    ¬ ((rootSpace a χ).toSubmodule ≤ V ∧ (rootSpace a (-χ)).toSubmodule ≤ V) := by
  dsimp only
  rintro ⟨hpos, hneg⟩
  have he := hpos hE
  have hf' := hneg hF
  have hbr := (LieGroups.homLieHom (I := IB) (J := IG) i hi).range.lie_mem he hf'
  have hh : φ sl2H ∈
      (LieGroups.homLieDifferential (I := IB) (J := IG) i).toLinearMap.range := by
    rw [← sl2_isSl2Triple.lie_e_f, φ.map_lie]
    exact hbr
  exact not_rankOne_generators_mem_solvable_differential_range f hf hfn φ hφ i hi
    ⟨hh, he, hf'⟩

end Langlands.RealCoveringGroups

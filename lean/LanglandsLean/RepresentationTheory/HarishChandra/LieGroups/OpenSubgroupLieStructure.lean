import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # The restricted Lie structure on an open subgroup -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  (S : Subgroup G) [hS : Fact (IsOpen (S : Set G))]

local notation "O" => TopologicalSpace.Opens.mk (S : Set G) hS.out

/-- The atlas of an open subgroup is the restricted atlas of its ambient group.

Blueprint: harish_chandra.differentiating_actions, unitary_shimura.smooth_cover_product_factors
-/
@[instance_reducible] def openSubgroupChartedSpace : ChartedSpace H S := inferInstanceAs (ChartedSpace H O)

attribute [local instance] openSubgroupChartedSpace

/-- The restricted atlas makes an open subgroup a Lie group.

Blueprint: unitary_shimura.smooth_cover_product_factors
-/
theorem openSubgroupLieGroup : LieGroup I ∞ S := by
  refine { compatible := (inferInstance : IsManifold I ∞ O).compatible
           contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · apply (ContMDiff.subtypeVal_comp_iff O _).mp
    change ContMDiff (I.prod I) I ∞ (fun p : S × S ↦ (p.1 : G) * (p.2 : G))
    have hi := contMDiff_subtype_val (I := I) (U := O) (n := ∞)
    exact (hi.comp contMDiff_fst).mul (hi.comp contMDiff_snd)
  · apply (ContMDiff.subtypeVal_comp_iff O _).mp
    change ContMDiff I I ∞ (fun x : S ↦ (x : G)⁻¹)
    exact (contMDiff_subtype_val (I := I) (U := O) (n := ∞)).inv

end Langlands.RealCoveringGroups

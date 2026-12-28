import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactPathChange
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactTangentSum

/-! # Changing the real spanning family of a compact form -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

variable {K J I : Type*} [Group K] [Fintype J] [Fintype I]
  {G : ComplexAffineGroup K} {Z : J → G.Lie} (M : CompactRealForm G Z) (Y : I → G.Lie)
  (hr : ∀ i, Y i ∈ Submodule.span ℝ (Set.range Z))
  (hc : ∀ j, Z j ∈ Submodule.span ℂ (Set.range Y))

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The compact group and measure with the new directions.

Blueprint: harish_chandra.change_compact_directions
-/
def CompactRealForm.changeDirections : CompactRealForm G Y where
  L := M.L
  a := M.a
  injective := M.injective
  continuous := M.continuous
  dense := M.dense
  conjugate := M.conjugate
  μ := M.μ
  paths := by
    choose c he using fun j ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hc j)
    refine M.paths.change c (fun j f ↦ ?_) (fun k i ↦ M.tangent_span (hr i) k)
    let L : G.Lie →ₗ[ℂ] G.Coord :=
      { toFun := fun D ↦ D.val f
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have h := congrArg L (he j).symm
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h

/-- The morphism of the compact real group is unchanged.

Blueprint: harish_chandra.change_compact_directions
-/
theorem CompactRealForm.changeDirections_apply (k : M.L) :
    (M.changeDirections Y hr hc).a k = M.a k := rfl

end Langlands.HarishChandra.Jacquet

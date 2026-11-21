import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalCayleyChart
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactWeyl
import Mathlib.Topology.Algebra.Group.Matrix

/-! # The Cayley atlas on the compact subgroup of the special linear group -/

noncomputable section

open Matrix Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "SO" => (Matrix.specialOrthogonalGroup J ℝ : Type _)
local notation "K" => (specialLinearOrthogonalSubgroup J : Type _)
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₛ" => 𝓘(ℝ, ↥S)
local notation "e" => (specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J))

set_option backward.isDefEq.respectTransparency false in
/-- The matrix isomorphism from the special orthogonal group to the compact
special linear subgroup is a homeomorphism for the induced topologies.

Blueprint: unitary_shimura.type_a_compact_cayley_atlas
-/
def specialOrthogonalHomeomorphSpecialLinearOrthogonalSubgroup : SO ≃ₜ K := by
  refine ⟨(e).toEquiv, ?_, ?_⟩
  · change Continuous e
    apply IsInducing.subtypeVal.continuous_iff.mpr
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact continuous_subtype_val
  · change Continuous (e).symm
    apply IsInducing.subtypeVal.continuous_iff.mpr
    have he (k : K) : ((e).symm k).val = k.val.val :=
      congrArg (fun g : K ↦ g.val.val) ((e).apply_symm_apply k)
    change Continuous (fun k : K ↦ ((e).symm k).val)
    simp_rw [he]
    exact continuous_subtype_val.comp continuous_subtype_val

local notation "h" => (specialOrthogonalHomeomorphSpecialLinearOrthogonalSubgroup (J := J))

/-- The compact special linear subgroup carries the pullback of the Cayley atlas
along its inverse matrix isomorphism to the special orthogonal group.

Blueprint: unitary_shimura.type_a_compact_cayley_atlas
-/
@[instance_reducible]
def typeACompactCayleyChartedSpace : ChartedSpace ↥S K :=
  localHomeomorphPullbackChartedSpace (h).symm.isLocalHomeomorph

/-- The pulled-back Cayley atlas makes the compact special linear subgroup a Lie group.

Blueprint: unitary_shimura.type_a_compact_cayley_atlas
-/
theorem typeACompactCayleyLieGroup :
    let := typeACompactCayleyChartedSpace (J := J)
    LieGroup Iₛ ∞ K := by
  let := typeACompactCayleyChartedSpace (J := J)
  exact localHomeomorphPullback_lieGroup (e).symm.toMonoidHom (h).symm.isLocalHomeomorph

/-- The compact special linear subgroup is compact in its matrix topology.

Blueprint: unitary_shimura.type_a_compact_cayley_atlas
-/
theorem compactSpace_typeACompactCayley : CompactSpace K := by
  refine ⟨?_⟩
  rw [← (h).surjective.range_eq]
  exact isCompact_range (h).continuous

/-- The inverse matrix isomorphism to the special orthogonal group is smooth.

Blueprint: unitary_shimura.type_a_compact_cayley_atlas
-/
theorem contMDiff_typeACompactCayley_to_specialOrthogonal :
    let := typeACompactCayleyChartedSpace (J := J)
    ContMDiff Iₛ Iₛ ∞ (e).symm := by
  let := typeACompactCayleyChartedSpace (J := J)
  exact (localHomeomorphPullback_isLocalDiffeomorph
    (V := ↥S) (h).symm.isLocalHomeomorph).contMDiff

set_option backward.isDefEq.respectTransparency false in
/-- The matrix isomorphism to the compact special linear subgroup is smooth.

Blueprint: unitary_shimura.type_a_compact_cayley_atlas
-/
theorem contMDiff_specialOrthogonal_to_typeACompactCayley :
    let := typeACompactCayleyChartedSpace (J := J)
    ContMDiff Iₛ Iₛ ∞ e := by
  let := typeACompactCayleyChartedSpace (J := J)
  let hq := localHomeomorphPullback_isLocalDiffeomorph (V := ↥S) (h).symm.isLocalHomeomorph
  let q := hq.diffeomorphOfBijective (h).symm.bijective
  exact q.symm.contMDiff.congr fun x ↦ (e).symm.injective
    (((e).symm_apply_apply x).trans (q.apply_symm_apply x).symm)

namespace TypeACompactCayley

scoped instance chartedSpace : ChartedSpace ↥S K := typeACompactCayleyChartedSpace

scoped instance lieGroup : LieGroup Iₛ ∞ K := typeACompactCayleyLieGroup

scoped instance compactSpace : CompactSpace K := compactSpace_typeACompactCayley

end TypeACompactCayley

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-! # The inherited Lie structure on an intersection inside the Levi -/

noncomputable section

open Topology
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

set_option backward.isDefEq.respectTransparency false in
/-- The intersection subgroup in the ambient group and its counterpart
inside the Levi are smoothly isomorphic for the transported Lie structure.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_lieGroup_comap_subtype_of_inf
    {G ED EL : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup ED] [NormedSpace ℝ ED] [FiniteDimensional ℝ ED]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
    (B L : Subgroup G) [IsTopologicalGroup L]
    [ChartedSpace ED ↥(B ⊓ L)] [LieGroup (Chart ED) ∞ ↥(B ⊓ L)]
    [ChartedSpace EL L] [LieGroup (Chart EL) ∞ L] :
    let D := B.comap L.subtype
    ∃ c : ChartedSpace ED D, let := c
      ∃ _ : LieGroup (Chart ED) ∞ D,
        ∃ e : D ≃* ↥(B ⊓ L),
          (∀ x : D, (e x : G) = (x : L)) ∧
          ContMDiff (Chart ED) (Chart ED) ∞ e ∧
          ContMDiff (Chart ED) (Chart ED) ∞ e.symm ∧
          ContMDiff (Chart ED) (Chart EL) ∞ D.subtype := by
  intro D
  let : CompleteSpace ED := FiniteDimensional.complete ℝ ED
  let : CompleteSpace EL := FiniteDimensional.complete ℝ EL
  let e : D ≃* ↥(B ⊓ L) :=
    { toFun := fun x ↦ ⟨(x : L), x.property, (x : L).property⟩
      invFun := fun y ↦ ⟨⟨y, y.property.2⟩, y.property.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have he : Continuous e :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hei : Continuous e.symm :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _
  let E : D ≃ₜ ↥(B ⊓ L) := ⟨e.toEquiv, he, hei⟩
  let h : IsLocalHomeomorph e := E.isLocalHomeomorph
  let c := localHomeomorphPullbackChartedSpace (V := ED) h
  let := c
  let l := localHomeomorphPullback_lieGroup (V := ED) e.toMonoidHom h
  let := l
  have hd := localHomeomorphPullback_isLocalDiffeomorph (V := ED) h
  have hD : ContMDiff (Chart ED) (Chart EL) ∞ D.subtype :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom D.subtype continuous_subtype_val
  exact ⟨c, l, e, fun _ ↦ rfl, hd.contMDiff,
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.symm.toMonoidHom hei, hD⟩

end Langlands.RealCoveringGroups


import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCartanCenterFactors

/-!
# Assembling the associated Cartan image

The home entry is `unitary_shimura.associated_root_datum_and_cartan_image`.
For the actual real split tori, equality of the compact images and surjectivity
on positive components imply the full centre-image assertion. This is an
assembly theorem: the compact equality and positive surjectivity must be proved
separately for the prescribed associated map.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Topology

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ

local instance imageAssemblyOver (T : Grp (Over S)) : T.X.left.Over S := ⟨T.X.hom⟩
local instance imageAssemblyGrpObj (T : Grp (Over S)) : GrpObj (T.X.left.asOver S) := T.grp
local instance imageAssemblyTopology (T : Grp (Over S)) :
    TopologicalSpace (pt ⟶ T.X) := realPointsTopology T.X.left
local instance imageAssemblyTopologicalGroup (T : Grp (Over S)) [IsAffine T.X.left] :
    IsTopologicalGroup (pt ⟶ T.X) := realPoints_isTopologicalGroup (G := T.X.left)

variable {A A' : Grp (Over S)} [IsAffine A.X.left] [IsAffine A'.X.left]
  [Smooth (A.X.left ↘ S)] [Smooth (A'.X.left ↘ S)]
  {E : Type*} [Group E]

set_option backward.isDefEq.respectTransparency false in
/-- Equality of the compact image with the restricted centre image, together
with positive-component surjectivity, identifies the entire real Cartan image
with the centre image of its double cover.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem range_splitTorusMap_eq_doubleCover_center_image
    (hA : IsSplitTorus ℝ A) (hA' : IsSplitTorus ℝ A')
    (f : A' ⟶ A) (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ A.X) E)
    (M : Subgroup (pt ⟶ A.X)) (M' : Subgroup (pt ⟶ A'.X))
    (hM : ∀ x, x ∈ M ↔ x ^ 2 = 1) (hM' : ∀ x, x ∈ M' ↔ x ^ 2 = 1)
    (hcompact : M'.map ((yonedaGrp.map f).app (op pt)).hom =
      (Subgroup.center (C.preimage M)).map (M.subtype.comp (C.proj.subgroupComap M)))
    (hpositive : (Subgroup.connectedComponentOfOne (pt ⟶ A'.X)).map
      ((yonedaGrp.map f).app (op pt)).hom = Subgroup.connectedComponentOfOne (pt ⟶ A.X)) :
    ((yonedaGrp.map f).app (op pt)).hom.range = (Subgroup.center E).map C.proj := by
  let fR : (pt ⟶ A'.X) →* (pt ⟶ A.X) := ((yonedaGrp.map f).app (op pt)).hom
  obtain ⟨ms, ps, _, _, hsource, _, _⟩ :=
    exists_continuous_splitTorus_cartan_factors A' hA' M' hM'
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    have hm : fR (ms a) ∈
        (Subgroup.center (C.preimage M)).map (M.subtype.comp (C.proj.subgroupComap M)) := by
      rw [← hcompact]
      exact ⟨(ms a : pt ⟶ A'.X), (ms a).property, rfl⟩
    obtain ⟨z, hz, hzproj⟩ := hm
    have hmcenter : fR (ms a) ∈ (Subgroup.center E).map C.proj := by
      apply (mem_splitTorus_doubleCover_center_image_iff_factors A hA C M hM _).mpr
      refine ⟨C.proj.subgroupComap M z, ⟨z, hz, rfl⟩, 1, ?_⟩
      change C.proj z = fR (ms a) at hzproj
      change C.proj z * 1 = fR (ms a)
      simpa only [mul_one] using hzproj
    have hp : fR (ps a) ∈ Subgroup.connectedComponentOfOne (pt ⟶ A.X) := by
      rw [← hpositive]
      exact ⟨(ps a : pt ⟶ A'.X), (ps a).property, rfl⟩
    change fR a ∈ (Subgroup.center E).map C.proj
    rw [← hsource a, map_mul]
    exact ((Subgroup.center E).map C.proj).mul_mem hmcenter
      (splitTorus_identityComponent_le_doubleCover_center_image A hA C hp)
  · intro hx
    obtain ⟨m, hm, p, hmp⟩ :=
      (mem_splitTorus_doubleCover_center_image_iff_factors A hA C M hM x).mp hx
    have hmimage : (m : pt ⟶ A.X) ∈ M'.map fR := by
      rw [hcompact]
      obtain ⟨z, hz, hzproj⟩ := hm
      exact ⟨z, hz, congrArg Subtype.val hzproj⟩
    obtain ⟨a, _, ha⟩ := hmimage
    have hpimage : (p : pt ⟶ A.X) ∈
        (Subgroup.connectedComponentOfOne (pt ⟶ A'.X)).map fR := by
      rw [hpositive]
      exact p.property
    obtain ⟨b, _, hb⟩ := hpimage
    refine ⟨a * b, ?_⟩
    change fR (a * b) = x
    rw [map_mul, ha, hb]
    exact hmp

end Langlands.RealCoveringGroups
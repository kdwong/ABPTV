import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCartanCenterFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanImageTransport

/-!
# The original split Cartan image from its compact and positive parts

The home entry is `unitary_shimura.associated_root_datum_and_cartan_image`.
The original algebraic torus inclusion gives its canonical equivalence with
the actual Cartan subgroup. The cover is restricted to that subgroup and
expressed in the torus coordinates using this equivalence. The full image
conclusion is then returned to the original ambient group, without replacing
the total group of the original inverse-image Cartan cover.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Topology

namespace Langlands.RealCoveringGroups

/-!
## Assembling the associated Cartan image

The home entry is `unitary_shimura.associated_root_datum_and_cartan_image`.
For the actual real split tori, equality of the compact images and surjectivity
on positive components imply the full centre-image assertion. This is an
assembly theorem: the compact equality and positive surjectivity must be proved
separately for the prescribed associated map.
-/

section

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  RealGroupPoints.topologicalGroup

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

end

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "Torus" T:arg => Subobject.underlying.obj T

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  RealGroupPoints.topologicalGroup

variable {G A' : Grp (Over S)} {T : Subobject G}
  [IsAffine (Torus T).X.left] [Smooth ((Torus T).X.left ↘ S)]
  [IsAffine A'.X.left] [Smooth (A'.X.left ↘ S)]
  {E : Type*} [Group E]

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Once the compact and positive images of the prescribed map are proved,
its image under the original torus inclusion is exactly the projection of the
centre of the original inverse-image Cartan subgroup.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem original_splitCartan_image_eq_center_image
    (hT : IsSplitTorus ℝ (Torus T)) (hA' : IsSplitTorus ℝ A')
    (f : A' ⟶ Torus T)
    (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ G.X) E)
    (M : Subgroup (pt ⟶ (Torus T).X)) (M' : Subgroup (pt ⟶ A'.X))
    (hM : ∀ x, x ∈ M ↔ x ^ 2 = 1) (hM' : ∀ x, x ∈ M' ↔ x ^ 2 = 1) :
    let j : (pt ⟶ (Torus T).X) →* (pt ⟶ G.X) :=
      ((yonedaGrp.map T.arrow).app (op pt)).hom
    let CT := doubleCoverOfBaseEquiv (preimageCover C (subgroupSchemePoints G T pt))
      (MonoidHom.ofInjective (subgroupSchemePoints_injective G T pt)).symm
    M'.map ((yonedaGrp.map f).app (op pt)).hom =
      (Subgroup.center (CT.preimage M)).map (M.subtype.comp (CT.proj.subgroupComap M)) →
    (Subgroup.connectedComponentOfOne (pt ⟶ A'.X)).map
        ((yonedaGrp.map f).app (op pt)).hom =
      Subgroup.connectedComponentOfOne (pt ⟶ (Torus T).X) →
    (j.comp ((yonedaGrp.map f).app (op pt)).hom).range =
      (Subgroup.center (C.preimage (subgroupSchemePoints G T pt))).map
        (C.proj.comp (C.preimage (subgroupSchemePoints G T pt)).subtype) := by
  dsimp only
  intro hcompact hpositive
  apply range_comp_eq_original_center_image C _ (subgroupSchemePoints_injective G T pt)
  exact range_splitTorusMap_eq_doubleCover_center_image hT hA' f _ M M' hM hM'
    hcompact hpositive

end Langlands.RealCoveringGroups

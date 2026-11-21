import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanImageTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedCartanImageAssembly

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

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "Torus" T:arg => Subobject.underlying.obj T

local instance originalImageOver (G : Grp (Over S)) : G.X.left.Over S := ⟨G.X.hom⟩
local instance originalImageGrpObj (G : Grp (Over S)) : GrpObj (G.X.left.asOver S) := G.grp
local instance originalImageTopology (G : Grp (Over S)) :
    TopologicalSpace (pt ⟶ G.X) := realPointsTopology G.X.left
local instance originalImageTopologicalGroup (G : Grp (Over S)) [IsAffine G.X.left] :
    IsTopologicalGroup (pt ⟶ G.X) := realPoints_isTopologicalGroup (G := G.X.left)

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
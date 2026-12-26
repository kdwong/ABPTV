import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointStructures

/-!
# Smoothness of homomorphisms on real points

Home entry: `unitary_shimura.real_points_smooth_closed_embedding`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted

local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)

/-- The homomorphism induced on real points by a morphism of real algebraic groups. -/
abbrev realGroupHom {H G : Grp (Over S)} (f : H ⟶ G) :
    (pt ⟶ H.X) →* (pt ⟶ G.X) := ((yonedaGrp.map f).app (op pt)).hom

theorem realGroupHom_comp {A B C : Grp (Over S)}
    (f : A ⟶ B) (g : B ⟶ C) :
    (realGroupHom g).comp (realGroupHom f) = realGroupHom (f ≫ g) := by
  apply MonoidHom.ext
  intro x
  change (x ≫ f.hom.hom) ≫ g.hom.hom = x ≫ (f ≫ g).hom.hom
  rw [Category.assoc, Grp.comp_hom_hom]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A morphism of smooth affine real algebraic groups induces a smooth homomorphism
on real points. -/
theorem realGroupHom_smooth {A G : Grp (Over S)}
    [IsAffine A.X.left] [Smooth A.X.hom] [IsAffine G.X.left] [Smooth G.X.hom]
    (j : A ⟶ G) :
    ContMDiff (Chart A) (Chart G) ∞
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom) := by
  let k := j.hom.hom.left
  let : k.IsOver S := ⟨j.hom.hom.w⟩
  let : IsMonHom (k.asOver S) := by
    change IsMonHom j.hom.hom
    infer_instance
  exact contMDiff_realPointsMap A.X.left k

end Langlands.RealCoveringGroups

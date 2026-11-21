import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupHomSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedCartanDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusLogarithm

/-!
# The positive image of the associated Cartan map

The home entry is `unitary_shimura.associated_root_datum_and_cartan_image`.
The map on the actual real points sends the identity component onto the identity
component. This follows from the split-torus exponential and the invertible
associated differential. No component surjectivity is assumed.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Topology ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "Torus" T:arg => Subobject.underlying.obj T
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)

local instance positiveImageOver (Q : Grp (Over S)) : Q.X.left.Over S := ⟨Q.X.hom⟩
local instance positiveImageSmooth (Q : Grp (Over S)) [Smooth (Q.X.left ↘ S)] :
    Smooth Q.X.hom := inferInstanceAs (Smooth (Q.X.left ↘ S))
local instance positiveImageGrpObj (Q : Grp (Over S)) : GrpObj (Q.X.left.asOver S) := Q.grp
local instance positiveImageTopology (Q : Grp (Over S)) :
    TopologicalSpace (pt ⟶ Q.X) := realPointsTopology Q.X.left
local instance positiveImageTopologicalGroup (Q : Grp (Over S)) [IsAffine Q.X.left] :
    IsTopologicalGroup (pt ⟶ Q.X) := realPoints_isTopologicalGroup (G := Q.X.left)
local instance positiveImageT2 (Q : Grp (Over S)) [IsAffine Q.X.left] :
    T2Space (pt ⟶ Q.X) := realPoints_t2Space Q.X.left
local instance positiveImageCharts (Q : Grp (Over S)) [IsAffine Q.X.left]
    [Smooth (Q.X.left ↘ S)] : ChartedSpace (Model Q) (pt ⟶ Q.X) :=
  realPointsChartedSpace Q.X.left
local instance positiveImageLieGroup (Q : Grp (Over S)) [IsAffine Q.X.left]
    [Smooth (Q.X.left ↘ S)] : LieGroup (Chart Q) ∞ (pt ⟶ Q.X) :=
  realPoints_lieGroup Q.X.left

section TorusMap

variable {A B : Grp (Over S)} [IsAffine A.X.left] [IsAffine B.X.left]
  [Smooth (A.X.left ↘ S)] [Smooth (B.X.left ↘ S)]


set_option backward.isDefEq.respectTransparency false in
/-- A homomorphism of real split tori with surjective differential maps its
identity component onto the target identity component.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem map_splitTorus_identityComponent_of_surjective_differential
    (hA : IsSplitTorus ℝ A) (hB : IsSplitTorus ℝ B) (f : A ⟶ B)
    (hf : Function.Surjective (cartanMapDifferential f)) :
    (Subgroup.connectedComponentOfOne (pt ⟶ A.X)).map
      ((yonedaGrp.map f).app (op pt)).hom =
      Subgroup.connectedComponentOfOne (pt ⟶ B.X) := by
  let fR : (pt ⟶ A.X) →* (pt ⟶ B.X) := ((yonedaGrp.map f).app (op pt)).hom
  have hs := realGroupHom_smooth f
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    change fR a ∈ connectedComponent (1 : pt ⟶ B.X)
    simpa only [map_one] using hs.continuous.mapsTo_connectedComponent
      (1 : pt ⟶ A.X) ha
  · intro hb
    have hb' : b ∈ Set.range (lieGroupExp (I := Chart B) (G := pt ⟶ B.X)) := by
      rw [range_splitTorus_lieGroupExp B hB]
      exact hb
    obtain ⟨Y, rfl⟩ := hb'
    obtain ⟨X, hX⟩ := hf Y
    refine ⟨lieGroupExp (I := Chart A) (G := pt ⟶ A.X) X, ?_, ?_⟩
    · rw [← range_splitTorus_lieGroupExp A hA]
      exact ⟨X, rfl⟩
    · change fR (lieGroupExp (I := Chart A) X) = _
      rw [lieGroupExp_naturality fR hs]
      exact congrArg (lieGroupExp (I := Chart B) (G := pt ⟶ B.X)) hX

end TorusMap

section Associated

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module ℚ X] [Module ℚ Y]
  (P : RootPairing I ℚ X Y) [Fintype I] [P.IsRootSystem]
  {G G' : Grp (Over S)} {T : Subobject G} {T' : Subobject G'}
  [IsAffine (Torus T).X.left] [Smooth ((Torus T).X.left ↘ S)]
  [IsAffine (Torus T').X.left] [Smooth ((Torus T').X.left ↘ S)]

local notation "Original" => rootDatumOnCoweightLattice P (P.corootSpan ℤ)
  (corootSpan_le_integralCoweightLattice P) le_rfl

/-- The associated map for the retained root datum is surjective on the
positive factors of the actual real split Cartans.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem associatedCartanMap_identityComponent_retained [P.IsCrystallographic]
    (original : SplitRealRootDatum Original G T)
    (sharp : SplitRealRootDatum (associatedRootDatum P) G' T')
    (f : Torus T' ⟶ Torus T)
    (hf : ∀ y, sharp.cocharacter y ≫ f = original.cocharacter
      (associatedLatticeMap P (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap (P.corootSpan ℤ) y)) :
    (Subgroup.connectedComponentOfOne (pt ⟶ (Torus T').X)).map
      ((yonedaGrp.map f).app (op pt)).hom =
      Subgroup.connectedComponentOfOne (pt ⟶ (Torus T).X) := by
  obtain ⟨e, he⟩ := exists_associatedCartanDifferential_equiv_retained P original sharp f hf
  apply map_splitTorus_identityComponent_of_surjective_differential sharp.split original.split
  rw [← he]
  exact e.surjective

/-- The associated map for the dual root datum is surjective on the
positive factors of the actual real split Cartans.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem associatedCartanMap_identityComponent_dual [P.IsNotG2]
    (long : I)
    (hmax : ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root long) (P.root long))
    (original : SplitRealRootDatum Original G T)
    (sharp : SplitRealRootDatum (associatedDualRootDatum P long hmax) G' T')
    (f : Torus T' ⟶ Torus T)
    (hf : ∀ y, sharp.cocharacter y ≫ f = original.cocharacter
      (associatedLatticeMap P.flip (associatedDualScaling P long).toLinearMap (P.corootSpan ℤ) y)) :
    (Subgroup.connectedComponentOfOne (pt ⟶ (Torus T').X)).map
      ((yonedaGrp.map f).app (op pt)).hom =
      Subgroup.connectedComponentOfOne (pt ⟶ (Torus T).X) := by
  obtain ⟨e, he⟩ := exists_associatedCartanDifferential_equiv_dual P long hmax original sharp f hf
  apply map_splitTorus_identityComponent_of_surjective_differential sharp.split original.split
  rw [← he]
  exact e.surjective

end Associated

end Langlands.RealCoveringGroups

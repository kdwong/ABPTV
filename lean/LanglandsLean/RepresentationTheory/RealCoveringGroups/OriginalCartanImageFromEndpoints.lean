import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactImageFromEndpoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanIdentification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitCartanImageAssembly
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NestedCartanCoverCenter

/-! # Original compact and full Cartan images from endpoint data

The compact equality is extended to the full original Cartan using the actual
positive-factor image and canonical subgroup transport. The underlying total group
is always the original cover or its actual inverse-image subgroup.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj commutatorElement Classical
namespace Langlands.RealCoveringGroups
local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "Torus" T:arg => Subobject.underlying.obj T

local instance endpointImageOver (G : Grp (Over S)) : G.X.left.Over S := ⟨G.X.hom⟩
local instance endpointImageGrp (G : Grp (Over S)) : GrpObj (G.X.left.asOver S) := G.grp
local instance endpointImageTopology (G : Grp (Over S)) :
    TopologicalSpace (pt ⟶ G.X) := realPointsTopology G.X.left
local instance endpointImageTopologicalGroup (G : Grp (Over S)) [IsAffine G.X.left] :
    IsTopologicalGroup (pt ⟶ G.X) := realPoints_isTopologicalGroup (G := G.X.left)

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Both original Cartan image statements follow from original endpoints and
the positive image; no coordinate-equivalence or nested-cover equality is assumed. -/
theorem original_cartan_images_of_root_endpoints
    {I J K X Y X' Y' E : Type*}
    [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    [AddCommGroup X'] [AddCommGroup Y'] [Module.Free ℤ Y'] [Module.Finite ℤ Y']
    [Group E] (P : RootPairing I ℚ X Y) [Fintype I] [P.IsRootSystem] [P.IsCrystallographic]
    (long : I) (t : I → ℤ) (ht : ∀ i, (t i : ℚ) * relativeRootLength P long i = 1)
    {D' : RootDatum K X' Y'} {G G' : Grp (Over S)} {T : Subobject G} {T' : Subobject G'}
    (d : SplitRealRootDatum (rootDatumOnCoweightLattice P (P.corootSpan ℤ)
      (corootSpan_le_integralCoweightLattice P) le_rfl) G T)
    (d' : SplitRealRootDatum D' G' T')
    [IsAffine (Torus T).X.left] [Smooth ((Torus T).X.left ↘ S)]
    [IsAffine (Torus T').X.left] [Smooth ((Torus T').X.left ↘ S)]
    (f : Torus T' ⟶ Torus T) (ψ : Y' →ₗ[ℤ] P.corootSpan ℤ)
    (hf : ∀ y, d'.cocharacter y ≫ f = d.cocharacter (ψ y))
    (hψ : ∀ x, x ∈ ψ.range ↔ ∀ y, (2 : ℤ) ∣ integralNormalizedCorootForm P long t ht x y)
    (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ G.X) E)
    (M : Subgroup (pt ⟶ G.X)) (m : J → C.preimage M)
    (hm : Subgroup.closure (Set.range m) = ⊤) (r : I ≃ J)
    (hproj : ∀ i, C.proj (m (r i) : E) =
      ((yonedaGrp.map T.arrow).app (op pt)).hom
        (cocharacterRealMap (d.cocharacter (P.corootSpanMem ℤ i)) (-1)))
    (metaplectic : I → Prop) (hmeta : ∀ i, metaplectic i ↔ ¬ (2 : ℤ) ∣ t i)
    (hcomm : ∀ i j, ⁅m (r i), m (r j)⁆ =
      if metaplectic i ∧ metaplectic j then
        (preimageCover C M).z ^ P.pairingIn ℤ i j else 1)
    [Module.Free ℤ (P.corootSpan ℤ)] [Module.Finite ℤ (P.corootSpan ℤ)]
    (M' : Subgroup (pt ⟶ (Torus T').X)) (hM' : ∀ p, p ∈ M' ↔ p ^ 2 = 1)
    (N : Subgroup (pt ⟶ (Torus T).X)) (hN : ∀ p, p ∈ N ↔ p ^ 2 = 1)
    (hpositive : (Subgroup.connectedComponentOfOne (pt ⟶ (Torus T').X)).map
      ((yonedaGrp.map f).app (op pt)).hom =
      Subgroup.connectedComponentOfOne (pt ⟶ (Torus T).X)) :
    (M'.map (((yonedaGrp.map T.arrow).app (op pt)).hom.comp
      ((yonedaGrp.map f).app (op pt)).hom) =
      (Subgroup.center (C.preimage M)).map (C.proj.comp (C.preimage M).subtype)) ∧
    ((((yonedaGrp.map T.arrow).app (op pt)).hom.comp
      ((yonedaGrp.map f).app (op pt)).hom).range =
      (Subgroup.center (C.preimage (subgroupSchemePoints G T pt))).map
        (C.proj.comp (C.preimage (subgroupSchemePoints G T pt)).subtype)) := by
  have hcompact := original_compact_image_of_root_endpoints P long t ht d d' f ψ hf hψ
    C M m hm r hproj metaplectic hmeta hcomm M' hM'
  refine ⟨hcompact, ?_⟩
  obtain ⟨q, hqval, hq⟩ :=
    exists_surjective_originalCompactSignMap_of_endpoints P d C M m hm r hproj
  have hMN := originalCompactCartan_eq_map_squareOne_of_signMap d N hN M q hq hqval
  have hcompact' := hcompact
  rw [hMN] at hcompact'
  have hc := compact_center_image_of_ambient_equality C
    ((yonedaGrp.map T.arrow).app (op pt)).hom
    (subgroupSchemePoints_injective G T pt) N M'
    ((yonedaGrp.map f).app (op pt)).hom hcompact'
  exact original_splitCartan_image_eq_center_image d.split d'.split f C N M' hN hM'
    hc hpositive

end Langlands.RealCoveringGroups


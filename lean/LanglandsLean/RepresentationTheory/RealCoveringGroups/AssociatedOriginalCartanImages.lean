import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanImageFromEndpoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualAssociatedLatticeImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedPositiveCartanImage

/-! # Actual retained and dual associated Cartan images

Both lattice radicals and positive-factor images are derived for the actual
associated root datum. Original normalized endpoint data remain explicit;
they are supplied by the separate geometric endpoint construction.
Home entry: `unitary_shimura.associated_root_datum_and_cartan_image`.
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

local instance associatedOriginalImageOver (G : Grp (Over S)) : G.X.left.Over S := ⟨G.X.hom⟩
local instance associatedOriginalImageGrp (G : Grp (Over S)) : GrpObj (G.X.left.asOver S) := G.grp
local instance associatedOriginalImageTopology (G : Grp (Over S)) :
    TopologicalSpace (pt ⟶ G.X) := realPointsTopology G.X.left
local instance associatedOriginalImageTopologicalGroup (G : Grp (Over S)) [IsAffine G.X.left] :
    IsTopologicalGroup (pt ⟶ G.X) := realPoints_isTopologicalGroup (G := G.X.left)

local instance associatedOriginalImageLatticeFree {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : Submodule ℤ V) [Module.Finite ℤ L] : Module.Free ℤ L := by
  let : IsAddTorsionFree V := IsAddTorsionFree.of_module_rat V
  exact Module.free_of_finite_type_torsion_free'
set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Both original Cartan images in the retained branch, with the lattice
radical and positive surjectivity derived rather than assumed. -/
theorem associated_original_cartan_images_retained
    {I J X Y E : Type*}
    [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    [Group E] (P : RootPairing I ℚ X Y) [Fintype I] [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible]
    (long : I)
    (hmax : ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root long) (P.root long))
    (t : I → ℤ) (ht : ∀ i, (t i : ℚ) * relativeRootLength P long i = 1)
    {G G' : Grp (Over S)} {T : Subobject G} {T' : Subobject G'}
    (d : SplitRealRootDatum (rootDatumOnCoweightLattice P (P.corootSpan ℤ)
      (corootSpan_le_integralCoweightLattice P) le_rfl) G T)
    (hret : (∀ i, relativeRootLength P long i = 1) ∨ P.IsG2)
    (d' : SplitRealRootDatum (associatedRootDatum P) G' T')
    [IsAffine (Torus T).X.left] [Smooth ((Torus T).X.left ↘ S)]
    [IsAffine (Torus T').X.left] [Smooth ((Torus T').X.left ↘ S)]
    (f : Torus T' ⟶ Torus T)
    (hf : ∀ y, d'.cocharacter y ≫ f = d.cocharacter
      (associatedLatticeMap P (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap
        (P.corootSpan ℤ) y))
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
    (N : Subgroup (pt ⟶ (Torus T).X)) (hN : ∀ p, p ∈ N ↔ p ^ 2 = 1) :
    (M'.map (((yonedaGrp.map T.arrow).app (op pt)).hom.comp
      ((yonedaGrp.map f).app (op pt)).hom) =
      (Subgroup.center (C.preimage M)).map (C.proj.comp (C.preimage M).subtype)) ∧
    ((((yonedaGrp.map T.arrow).app (op pt)).hom.comp
      ((yonedaGrp.map f).app (op pt)).hom).range =
      (Subgroup.center (C.preimage (subgroupSchemePoints G T pt))).map
        (C.proj.comp (C.preimage (subgroupSchemePoints G T pt)).subtype)) := by
  exact original_cartan_images_of_root_endpoints P long t ht d d' f
    (associatedLatticeMap P (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap (P.corootSpan ℤ))
    hf (mem_range_associatedLatticeMap_of_retained_iff P long hmax t ht hret)
    C M m hm r hproj metaplectic hmeta hcomm M' hM' N hN
    (associatedCartanMap_identityComponent_retained P d d' f hf)

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Both original Cartan images for the dual associated datum, with the
lattice radical and positive surjectivity derived rather than assumed. -/
theorem associated_original_cartan_images_dual
    {I J X Y E : Type*}
    [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    [Group E] (P : RootPairing I ℚ X Y) [Fintype I] [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible] [P.IsNotG2]
    (long : I)
    (hmax : ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root long) (P.root long))
    (t : I → ℤ) (ht : ∀ i, (t i : ℚ) * relativeRootLength P long i = 1)
    {G G' : Grp (Over S)} {T : Subobject G} {T' : Subobject G'}
    (d : SplitRealRootDatum (rootDatumOnCoweightLattice P (P.corootSpan ℤ)
      (corootSpan_le_integralCoweightLattice P) le_rfl) G T)
    (d' : SplitRealRootDatum (associatedDualRootDatum P long hmax) G' T')
    [IsAffine (Torus T).X.left] [Smooth ((Torus T).X.left ↘ S)]
    [IsAffine (Torus T').X.left] [Smooth ((Torus T').X.left ↘ S)]
    (f : Torus T' ⟶ Torus T)
    (hf : ∀ y, d'.cocharacter y ≫ f = d.cocharacter
      (associatedLatticeMap P.flip (associatedDualScaling P long).toLinearMap
        (P.corootSpan ℤ) y))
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
    (N : Subgroup (pt ⟶ (Torus T).X)) (hN : ∀ p, p ∈ N ↔ p ^ 2 = 1) :
    (M'.map (((yonedaGrp.map T.arrow).app (op pt)).hom.comp
      ((yonedaGrp.map f).app (op pt)).hom) =
      (Subgroup.center (C.preimage M)).map (C.proj.comp (C.preimage M).subtype)) ∧
    ((((yonedaGrp.map T.arrow).app (op pt)).hom.comp
      ((yonedaGrp.map f).app (op pt)).hom).range =
      (Subgroup.center (C.preimage (subgroupSchemePoints G T pt))).map
        (C.proj.comp (C.preimage (subgroupSchemePoints G T pt)).subtype)) := by
  exact original_cartan_images_of_root_endpoints P long t ht d d' f
    (associatedLatticeMap P.flip (associatedDualScaling P long).toLinearMap (P.corootSpan ℤ))
    hf (mem_range_associatedDualLatticeMap_iff P long _
      (cast_integralNormalizedCorootForm P long t ht))
    C M m hm r hproj metaplectic hmeta hcomm M' hM' N hN
    (associatedCartanMap_identityComponent_dual P long hmax d d' f hf)

end Langlands.RealCoveringGroups




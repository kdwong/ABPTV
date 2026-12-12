import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointTopology
import LanglandsLean.AlgebraicGeometry.SmoothReducedOverField
import LanglandsLean.AlgebraicGeometry.RealPoints
import LanglandsLean.AlgebraicGroups.ReductiveGroups.EtaleCentralIsogeny
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedMatrixRepresentation

/-! # The complex centers of a real étale isogeny -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups
open scoped CategoryTheory.MonObj MonoidalCategory

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "CC" => CommRingCat.of ℂ
local notation "CP" G:arg => (specOver ℝ ℂ ⟶ (Grp.X G))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- An étale surjective homomorphism of affine real algebraic groups is an
isomorphism if its smooth geometrically connected source has finite center
on complex points of order at most the corresponding target center. The
comparison of orders may use finiteness of the target center.

Blueprint: unitary_shimura.algebraic_isogeny_center
-/
theorem isIso_of_etale_of_card_complexCenter_le_of_finite (G H : Grp (Over (Spec RR)))
    [IsAffine G.X.left] [IsAffine H.X.left] [Smooth G.X.hom]
    [LocallyOfFiniteType H.X.hom] [GeometricallyConnected G.X.hom]
    (f : G ⟶ H) [Etale f.hom.hom.left] [Surjective f.hom.hom.left]
    [Finite (Subgroup.center (CP G))]
    (hcard : Finite (Subgroup.center (CP H)) →
      Nat.card (Subgroup.center (CP G)) ≤ Nat.card (Subgroup.center (CP H))) :
    IsIso f.hom.hom.left := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
  let F := (Over.pullback i).mapGrp
  let G' := F.obj G
  let H' := F.obj H
  let f' : G' ⟶ H' := F.map f
  let : IsAffine G'.X.left := inferInstanceAs (IsAffine (pullback G.X.hom i))
  let : IsAffine H'.X.left := inferInstanceAs (IsAffine (pullback H.X.hom i))
  let : Smooth G'.X.hom :=
    MorphismProperty.baseChange_obj (P := @Smooth) i G.X inferInstance
  let : IsReduced G'.X.left :=
    isReduced_of_affine_smooth_over_field G'.X.hom
  let : LocallyOfFiniteType H'.X.hom :=
    MorphismProperty.baseChange_obj (P := @LocallyOfFiniteType) i H.X inferInstance
  let : GeometricallyConnected G'.X.hom :=
    MorphismProperty.baseChange_obj (P := @GeometricallyConnected) i G.X inferInstance
  let : Etale f'.hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @Etale) i f.hom.hom inferInstance
  let : Surjective f'.hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @Surjective) i f.hom.hom inferInstance
  let eG := (Subgroup.centerCongr (complexPointMulEquiv G)).toEquiv
  let eH := (Subgroup.centerCongr (complexPointMulEquiv H)).toEquiv
  let : Finite (Subgroup.center (𝟙_ (Over (Spec CC)) ⟶ G'.X)) := Finite.of_equiv _ eG
  have hiso : IsIso f'.hom.hom.left := by
    apply isIso_of_etale_of_card_center_le_of_finite G' H' f'
    intro hH
    let : Finite (Subgroup.center (𝟙_ (Over (Spec CC)) ⟶ H'.X)) := hH
    exact (Nat.card_congr eG).symm.le.trans
      ((hcard (Finite.of_equiv _ eH.symm)).trans (Nat.card_congr eH).le)
  have hcomm : pullback.fst G.X.hom i ≫ f.hom.hom.left =
      f'.hom.hom.left ≫ pullback.fst H.X.hom i := (pullback.lift_fst _ _ _).symm
  have hp : IsPullback (pullback.fst G.X.hom i) f'.hom.hom.left f.hom.hom.left
      (pullback.fst H.X.hom i) := by
    refine IsPullback.of_bot ?_ hcomm (IsPullback.of_hasPullback H.X.hom i)
    simpa only [Over.w f.hom.hom, show f'.hom.hom.left ≫ pullback.snd H.X.hom i =
      pullback.snd G.X.hom i from pullback.lift_snd _ _ _] using
      IsPullback.of_hasPullback G.X.hom i
  let : Flat i := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := MorphismProperty.isomorphisms Scheme)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hp.flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hiso

/-- An étale surjective comparison is an isomorphism when the finite
source center on complex points has order at most that of the target center.

Blueprint: unitary_shimura.algebraic_isogeny_center
-/
theorem isIso_of_etale_of_card_complexCenter_le (G H : Grp (Over (Spec RR)))
    [IsAffine G.X.left] [IsAffine H.X.left] [Smooth G.X.hom]
    [LocallyOfFiniteType H.X.hom] [GeometricallyConnected G.X.hom]
    (f : G ⟶ H) [Etale f.hom.hom.left] [Surjective f.hom.hom.left]
    [Finite (Subgroup.center (CP G))]
    (hcard : Nat.card (Subgroup.center (CP G)) ≤ Nat.card (Subgroup.center (CP H))) :
    IsIso f.hom.hom.left :=
  isIso_of_etale_of_card_complexCenter_le_of_finite G H f fun _ ↦ hcard

local notation "RP" G:arg => (specOver ℝ ℝ ⟶ (Grp.X G))

abbrev isoComparisonOver := fun G ↦ @RealGroupPoints.over G
abbrev isoComparisonGrp := fun G ↦ @RealGroupPoints.groupObject G
abbrev isoComparisonTopology := fun G ↦ @RealGroupPoints.topology G
attribute [local instance] isoComparisonOver isoComparisonGrp isoComparisonTopology

set_option backward.isDefEq.respectTransparency false in
/-- A homomorphism which is an isomorphism on underlying affine real
schemes induces a topological group isomorphism of the original real points.

Blueprint: unitary_shimura.algebraic_isogeny_center
-/
def realPointMulHomeomorphOfSchemeIso {G H : Grp (Over (Spec RR))}
    [IsAffine G.X.left] [IsAffine H.X.left] (f : G ⟶ H) [IsIso f.hom.hom.left] :
    RP G ≃ₜ* RP H := by
  let : IsIso ((Over.forget (Spec RR)).map f.hom.hom) :=
    inferInstanceAs (IsIso f.hom.hom.left)
  let : IsIso f.hom.hom := isIso_of_reflects_iso f.hom.hom (Over.forget (Spec RR))
  let e : G ≅ H := Grp.mkIso' (asIso f.hom.hom)
  refine { toMulEquiv := ((yonedaGrp.mapIso e).app (Opposite.op (specOver ℝ ℝ))).groupIsoToMulEquiv
           continuous_toFun := ?_
           continuous_invFun := ?_ }
  · let g := e.hom.hom.hom.left
    let : g.IsOver (Spec RR) := ⟨Over.w e.hom.hom.hom⟩
    let : IsMonHom (g.asOver (Spec RR)) := inferInstanceAs (IsMonHom e.hom.hom.hom)
    exact continuous_realPointsMap g
  · let g := e.inv.hom.hom.left
    let : g.IsOver (Spec RR) := ⟨Over.w e.inv.hom.hom⟩
    let : IsMonHom (g.asOver (Spec RR)) := inferInstanceAs (IsMonHom e.inv.hom.hom)
    exact continuous_realPointsMap g

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A central complex point of a smooth affine real algebraic group
remains central on points over any complex algebra.

Blueprint: unitary_shimura.algebraic_isogeny_center
-/
theorem complexPoint_map_mem_center (G : Grp (Over (Spec RR)))
    [IsAffine G.X.left] [Smooth G.X.hom]
    (x : CP G) (hx : x ∈ Subgroup.center (CP G))
    (B : Type) [CommRing B] [Algebra ℝ B] [Algebra ℂ B] [IsScalarTower ℝ ℂ B] :
    points.map ℝ G.X.left (IsScalarTower.toAlgHom ℝ ℂ B) x ∈
      Subgroup.center (points ℝ G.X.left B) := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
  let G' := (Over.pullback i).mapGrp.obj G
  let U := specOver ℂ B
  let : IsAffine G'.X.left := inferInstanceAs (IsAffine (pullback G.X.hom i))
  let : Smooth G'.X.hom := MorphismProperty.baseChange_obj (P := @Smooth) i G.X inferInstance
  let : IsReduced G'.X.left := isReduced_of_affine_smooth_over_field G'.X.hom
  let : IsSeparated G'.X.hom := by
    let : IsAffineHom G'.X.hom := isAffineHom_of_isAffine _
    infer_instance
  have hx' : complexPointMulEquiv G x ∈
      Subgroup.center (𝟙_ (Over (Spec CC)) ⟶ G'.X) :=
    ((Subgroup.centerCongr (complexPointMulEquiv G)) ⟨x, hx⟩).property
  let y : U ⟶ G'.X := CartesianMonoidalCategory.toUnit U ≫ complexPointMulEquiv G x
  have hy : y ∈ Subgroup.center (U ⟶ G'.X) :=
    mem_center_comp_toUnit_of_mem_center G' (complexPointMulEquiv G x) hx' U
  let v : specOver ℝ B ≅ (Over.map i).obj U :=
    Over.isoMk (Iso.refl (Spec (CommRingCat.of B))) (by
      change 𝟙 _ ≫ (Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) ≫ i) =
        Spec.map (CommRingCat.ofHom (algebraMap ℝ B))
      rw [Category.id_comp, show i = Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) from rfl,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsScalarTower.algebraMap_eq ℝ ℂ B])
  let e : (U ⟶ G'.X) ≃* (specOver ℝ B ⟶ G.X) :=
    (pullbackPointMulEquiv i G U).trans
      ((yonedaGrpObj G.X).mapIso v.op).groupIsoToMulEquiv
  have hproj : (complexPointMulEquiv G x).left ≫ pullback.fst G.X.hom i = x.left := by
    rw [complexPointMulEquiv_left_eq_pointOfComplexification]
    exact pointOfComplexification_fst G.X x
  have he : e y = points.map ℝ G.X.left (IsScalarTower.toAlgHom ℝ ℂ B) x := by
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ (pullbackPointMulEquiv i G U y).left =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) ≫ x.left
    rw [Category.id_comp, pullbackPointMulEquiv_left,
      show y.left = (CartesianMonoidalCategory.toUnit U).left ≫
        (complexPointMulEquiv G x).left from rfl,
      Category.assoc, hproj, Over.toUnit_left]
    rfl
  have hz : e y ∈ Subgroup.center (specOver ℝ B ⟶ G.X) :=
    ((Subgroup.centerCongr e) ⟨y, hy⟩).property
  rw [he] at hz
  exact hz

end Langlands.RealCoveringGroups

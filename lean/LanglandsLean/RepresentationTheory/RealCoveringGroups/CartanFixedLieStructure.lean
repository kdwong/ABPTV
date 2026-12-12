import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupHomSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointStructures
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedCompactness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieStructure
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Embedded Lie structure of the original Cartan fixed subgroup

The real points of the algebraic fixed subgroup are identified with the
original fixed subgroup by the real-point inclusion. The transported Lie
structure has the original subgroup operations and subspace topology.

## Knowledge base

The home entry is `unitary_shimura.cartan_fixed_lie_structure`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Topology
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

abbrev fixedComparison_over := fun G ↦ @RealGroupPoints.over G
abbrev fixedComparison_group := fun G ↦ @RealGroupPoints.groupObject G
abbrev fixedComparison_topology := fun G ↦ @RealGroupPoints.topology G
abbrev fixedComparison_smooth := fun G ↦ @RealGroupPoints.smooth G
abbrev fixedComparison_charts := fun G ↦ @RealGroupPoints.charts G
abbrev fixedComparison_lieGroup := fun G ↦ @RealGroupPoints.lieGroup G
attribute [local instance] fixedComparison_over fixedComparison_group fixedComparison_topology
  fixedComparison_smooth fixedComparison_charts fixedComparison_lieGroup

set_option backward.isDefEq.respectTransparency false in
/-- A smooth affine real algebraic group embedded by a closed immersion
gives an embedded Lie structure on the image of its real points. -/
theorem exists_lieGroup_realGroupHom_range
    {G Q : Grp (Over (Spec R))} [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine Q.X.left] [Smooth Q.X.hom]
    (f : Q ⟶ G) (hf : IsClosedImmersion f.hom.hom.left) :
    let U := (realGroupHom f).range
    ∃ (n : ℕ) (c : ChartedSpace (Fin n → ℝ) U), let := c
      LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ U ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ) ∞ U.subtype ∧
        ∀ x : U, Function.Injective
          (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ) U.subtype x) := by
  let i := f.hom.hom.left
  let : IsClosedImmersion i := hf
  let : i.IsOver (Spec R) := ⟨Over.w f.hom.hom⟩
  let : IsMonHom (i.asOver (Spec R)) := by
    change IsMonHom f.hom.hom
    infer_instance
  let : IsTopologicalGroup (S ⟶ G.X) := RealGroupPoints.topologicalGroup G
  let F := realGroupHom f
  obtain ⟨he, hs, hd⟩ : IsClosedEmbedding F ∧
      ContMDiff 𝓘(ℝ, Fin (realPointsDimension Q.X.left) → ℝ)
        𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ) ∞ F ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, Fin (realPointsDimension Q.X.left) → ℝ)
        𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ) F x)) :=
    realPointsMap_smoothClosedEmbedding Q.X.left i
  let c := embeddedImageChartedSpace (V := Fin (realPointsDimension Q.X.left) → ℝ)
    F he.toIsEmbedding
  exact ⟨realPointsDimension Q.X.left, c, embeddedImage_lieGroup F he.toIsEmbedding,
    (embeddedImage_subtype_smoothEmbedding F he.toIsEmbedding hs hd).2⟩

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]

set_option backward.isDefEq.respectTransparency false in
/-- The real points of a smooth closed subgroup scheme give an embedded Lie
subgroup of the original real-point group. -/
theorem exists_lieGroup_subgroupSchemeRealPoints (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P) (hS : Smooth (P : Grp (Over (Spec R))).X.hom) :
    ∃ (n : ℕ) (c : ChartedSpace (Fin n → ℝ) (subgroupSchemePoints G P S)),
      let := c
      LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (subgroupSchemePoints G P S) ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ) ∞
          (subgroupSchemePoints G P S).subtype ∧
        ∀ x : subgroupSchemePoints G P S, Function.Injective
          (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ)
            (subgroupSchemePoints G P S).subtype x) := by
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine (P : Grp (Over (Spec R))).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (P : Grp (Over (Spec R))).X.hom := hS
  exact exists_lieGroup_realGroupHom_range P.arrow hP

section IdentityComponent

abbrev fixedComparison_topologicalGroup := fun Q ↦ @RealGroupPoints.topologicalGroup Q
attribute [local instance] fixedComparison_topologicalGroup

/-- The subgroup of ambient real points obtained from the identity component
of the real points of a subgroup scheme.

Blueprint: unitary_shimura.smooth_cover_product_factors
-/
def subgroupSchemeIdentityComponent (P : Subobject G)
    [IsAffine (P : Grp (Over (Spec R))).X.left] : Subgroup (S ⟶ G.X) :=
  (((yonedaGrp.map P.arrow).app (Opposite.op S)).hom.comp
    (Subgroup.connectedComponentOfOne (S ⟶ (P : Grp (Over (Spec R))).X)).subtype).range

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The identity component of the real points of a smooth closed subgroup
scheme is closed and has the same ambient Lie algebra as the subgroup scheme.

Blueprint: unitary_shimura.smooth_cover_product_factors
-/
theorem exists_lieGroup_subgroupSchemeIdentityComponent (P : Subobject G)
    [IsAffine (P : Grp (Over (Spec R))).X.left]
    [Smooth (P : Grp (Over (Spec R))).X.hom]
    (hP : IsClosedSubgroupScheme G P) :
    let B := subgroupSchemeIdentityComponent G P
    let j : (S ⟶ (P : Grp (Over (Spec R))).X) →* (S ⟶ G.X) :=
      ((yonedaGrp.map P.arrow).app (Opposite.op S)).hom
    let V := Fin (realPointsDimension (P : Grp (Over (Spec R))).X.left) → ℝ
    let W := Fin (realPointsDimension G.X.left) → ℝ
    IsClosed (B : Set (S ⟶ G.X)) ∧
      ∃ c : ChartedSpace V B,
        let := c
        LieGroup 𝓘(ℝ, V) ∞ B ∧
        ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ B.subtype ∧
        (∀ x : B, Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) B.subtype x)) ∧
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) B.subtype 1).toLinearMap.range =
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) j 1).toLinearMap.range := by
  dsimp only
  let Q : Grp (Over (Spec R)) := P
  let i : Q.X.left ⟶ G.X.left := P.arrow.hom.hom.left
  let : IsClosedImmersion i := hP
  let : i.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
  let : IsMonHom (i.asOver (Spec R)) := by
    change IsMonHom P.arrow.hom.hom
    infer_instance
  let V := Fin (realPointsDimension Q.X.left) → ℝ
  let W := Fin (realPointsDimension G.X.left) → ℝ
  let T := Subgroup.connectedComponentOfOne (S ⟶ Q.X)
  let : LocallyConnectedSpace (S ⟶ Q.X) := ChartedSpace.locallyConnectedSpace V _
  have ho : IsOpen (T : Set (S ⟶ Q.X)) := isOpen_connectedComponent
  have hc : IsClosed (T : Set (S ⟶ Q.X)) := isClosed_connectedComponent
  let : Fact (IsOpen (T : Set (S ⟶ Q.X))) := ⟨ho⟩
  let : ChartedSpace V T := openSubgroupChartedSpace T
  let : LieGroup 𝓘(ℝ, V) ∞ T := openSubgroupLieGroup 𝓘(ℝ, V) T
  have hT : IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (T.subtype : T → (S ⟶ Q.X)) := by
    let O : TopologicalSpace.Opens (S ⟶ Q.X) := ⟨T, ho⟩
    change IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (Subtype.val : O → (S ⟶ Q.X))
    exact TauCeti.isLocalDiffeomorph_subtype_val (U := O)
  let j : (S ⟶ Q.X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (Opposite.op S)).hom
  obtain ⟨he, hs, hd⟩ : IsClosedEmbedding j ∧ ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ j ∧
      (∀ x : S ⟶ Q.X, Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) j x)) :=
    realPointsMap_smoothClosedEmbedding Q.X.left i
  let f := j.comp T.subtype
  have hef : IsClosedEmbedding f := he.comp (IsClosedEmbedding.subtypeVal hc)
  have hsf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ f := hs.comp hT.contMDiff
  have hdf (x : T) : Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) f x) := by
    change Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) (j ∘ T.subtype) x)
    rw [mfderiv_comp x (hs.mdifferentiableAt (by simp)) ((hT x).mdifferentiableAt (by simp))]
    exact (hd x).comp ((hT x).mfderivToContinuousLinearEquiv (by simp)).injective
  let c := embeddedImageChartedSpace (V := V) f hef.toIsEmbedding
  let := c
  obtain ⟨_, hsub, hsubd⟩ := embeddedImage_subtype_smoothEmbedding f hef.toIsEmbedding hsf hdf
  refine ⟨hef.isClosed_range, c, embeddedImage_lieGroup f hef.toIsEmbedding, hsub, hsubd, ?_⟩
  refine (embeddedImage_subtype_mfderiv_range f hef.toIsEmbedding hsf).trans ?_
  have hcomp (v : TangentSpace 𝓘(ℝ, V) (1 : T)) : @Eq W
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) f 1 v)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) j 1 (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) T.subtype 1 v)) :=
    mfderiv_comp_apply_of_eq 1 (hs.mdifferentiableAt (by simp))
      ((hT 1).mdifferentiableAt (by simp)) T.subtype.map_one v
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, (hcomp v).symm⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := ((hT 1).mfderivToContinuousLinearEquiv (by simp)).surjective v
    exact ⟨u, (hcomp u).trans (congrArg (fun x ↦ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) j 1 x : W)) hu)⟩

end IdentityComponent

/-- The original real fixed subgroup of an algebraic involution has its
embedded Lie structure in the original real-point group. -/
theorem exists_lieGroup_cartanFixedSubgroup (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) :
    ∃ (n : ℕ) (c : ChartedSpace (Fin n → ℝ) (cartanFixedSubgroup θ)),
      let := c
      LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (cartanFixedSubgroup θ) ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ) ∞
          (cartanFixedSubgroup θ).subtype ∧
        ∀ x : cartanFixedSubgroup θ, Function.Injective
          (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ)
            (cartanFixedSubgroup θ).subtype x) := by
  let P := equalizerSubobject ϑ (𝟙 G)
  have hP : IsClosedSubgroupScheme G P := by
    exact isClosedSubgroupScheme_equalizer G ϑ (𝟙 G)
  obtain ⟨hs, heq⟩ := smooth_equalizer_and_realPoints_eq_cartanFixedSubgroup G ϑ hϑ θ hθ
  let F (H : Subgroup (S ⟶ G.X)) : Prop :=
    ∃ (n : ℕ) (c : ChartedSpace (Fin n → ℝ) H),
      let := c
      LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ H ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ) ∞ H.subtype ∧
        ∀ x : H, Function.Injective (mfderiv 𝓘(ℝ, Fin n → ℝ)
          𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ) H.subtype x)
  have h : F (subgroupSchemePoints G P S) := exists_lieGroup_subgroupSchemeRealPoints G P hP hs
  exact heq ▸ h

/-- Comparison A1.3 for the original fixed subgroup and its original covering preimage.
Compactness follows from the compact-real-form condition for the given involution.

Blueprint: unitary_shimura.cartan_fixed_lie_structure
-/
theorem cartanFixedSubgroups_lieStructure
    {E W : Type*} [Group E] [TopologicalSpace E] [T2Space E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace W E] [LieGroup 𝓘(ℝ, W) ∞ E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
    (hC : IsLieGroupDoubleCover (IE := 𝓘(ℝ, W))
      (IG := 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ)) C)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    let K := cartanFixedSubgroup θ
    let Kt := C.preimage K
    CompactSpace K ∧ CompactSpace Kt ∧
      ∃ (n : ℕ) (c : ChartedSpace (Fin n → ℝ) K) (d : ChartedSpace (Fin n → ℝ) Kt),
        let := c
        let := d
        let I := 𝓘(ℝ, Fin n → ℝ)
        let J := 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ)
        ∃ (hK : LieGroup I ∞ K) (hKt : LieGroup I ∞ Kt),
          let := hK
          let := hKt
          (IsEmbedding (K.subtype : K → (S ⟶ G.X)) ∧
            ContMDiff I J ∞ (K.subtype : K → (S ⟶ G.X)) ∧
            ∀ x : K, Function.Injective (mfderiv I J K.subtype x)) ∧
          (IsEmbedding (Kt.subtype : Kt → E) ∧
            ContMDiff I 𝓘(ℝ, W) ∞ (Kt.subtype : Kt → E) ∧
            ∀ x : Kt, Function.Injective (mfderiv I 𝓘(ℝ, W) Kt.subtype x)) ∧
          IsLieGroupDoubleCover (IE := I) (IG := I) (preimageCover C K) ∧
          IsLocalDiffeomorph I I ∞ (fun x : Kt ↦ C.proj.subgroupComap K x) := by
  let K := cartanFixedSubgroup θ
  let : T2Space (S ⟶ G.X) := realPoints_t2Space G.X.left
  let : IsTopologicalGroup E := topologicalGroup_of_lieGroup 𝓘(ℝ, W) ∞
  have hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)) := hC.1
  have hKc : CompactSpace K :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  obtain ⟨n, c, hK, hi, hid⟩ := exists_lieGroup_cartanFixedSubgroup G ϑ hϑ θ hθ
  let := c
  let := hK
  let d := coverPreimageChartedSpace (V := Fin n → ℝ) C K hp
  let := d
  let hKt := coverPreimage_lieGroup (V := Fin n → ℝ) C K hp
  let := hKt
  have hloc := coverPreimage_proj_isLocalDiffeomorph (V := Fin n → ℝ) C K hp
  have hinc := coverPreimage_subtype_smoothEmbedding C K hp hC.isLocalDiffeomorph hi hid
  refine ⟨hKc, preimage_compactSpace C K hp, n, c, d, hK, hKt,
    ⟨IsEmbedding.subtypeVal, hi, hid⟩, hinc, ?_, hloc⟩
  exact ⟨preimage_proj_isCoveringMap C K hp, hloc.contMDiff⟩

end Langlands.RealCoveringGroups

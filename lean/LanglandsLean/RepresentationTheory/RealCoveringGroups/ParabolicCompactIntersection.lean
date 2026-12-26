import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointStructures
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRealPointCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedLieStructure

/-!
# The compact intersection of the original parabolic subgroup

Home entry: `unitary_shimura.parabolic_compact_differential`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme Topology
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted originalCompactComponentsLieGroup
  RealGroupPoints.topologicalGroup

set_option backward.isDefEq.respectTransparency false in
/-- An algebraic involution that inverts a real point restricts to an
involution of its algebraic centralizer.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem exists_involution_algebraicRealPointCentralizer
    (G : Grp (Over S)) (s : pt ⟶ G.X)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (hs : s ≫ ϑ.hom.hom = s⁻¹) :
    let L := algebraicRealPointCentralizer G s
    ∃ ϑL : (L : Grp (Over S)) ⟶ (L : Grp (Over S)),
      ϑL ≫ L.arrow = L.arrow ≫ ϑ ∧ ϑL ≫ ϑL = 𝟙 (L : Grp (Over S)) := by
  intro L
  let A : Grp (Over S) := L
  let a : A.X ⟶ G.X := L.arrow.hom.hom
  let z : A.X ⟶ G.X := realBaseStructureMap A.X ≫ s
  have hz : z ≫ ϑ.hom.hom = z⁻¹ := by
    dsimp only [z]
    rw [Category.assoc, hs, GrpObj.comp_inv]
  have hFix : a ≫ conjugationByRealPoint G.X.left s = a := by
    have h := equalizerSubobject_arrow_comp ((conjugationIsoByRealPoint G.X.left s).hom : G ⟶ G) (𝟙 G)
    have h' := congrArg (fun f : A ⟶ G ↦ f.hom.hom) (h.trans (Category.comp_id L.arrow))
    exact h'
  have hcomm : Commute z a := by
    rw [comp_conjugationByRealPoint, mul_inv_eq_iff_eq_mul] at hFix
    exact hFix
  have hθcomm : Commute z⁻¹ (a ≫ ϑ.hom.hom) := by
    have h := congrArg (fun x : A.X ⟶ G.X ↦ x ≫ ϑ.hom.hom) hcomm.eq
    change z⁻¹ * (a ≫ ϑ.hom.hom) = (a ≫ ϑ.hom.hom) * z⁻¹
    simpa only [MonObj.mul_comp, hz] using h
  have hf : L.Factors (L.arrow ≫ ϑ) := by
    change (equalizerSubobject ((conjugationIsoByRealPoint G.X.left s).hom : G ⟶ G) (𝟙 G)).Factors _
    apply equalizerSubobject_factors
    apply Grp.hom_ext
    simp only [Grp.comp_hom_hom, Grp.id_hom_hom]
    change (a ≫ ϑ.hom.hom) ≫ conjugationByRealPoint G.X.left s = a ≫ ϑ.hom.hom
    rw [comp_conjugationByRealPoint, mul_inv_eq_iff_eq_mul]
    exact (Commute.inv_left_iff.mp hθcomm).eq
  let ϑL := L.factorThru (L.arrow ≫ ϑ) hf
  have hL : ϑL ≫ L.arrow = L.arrow ≫ ϑ := Subobject.factorThru_arrow _ _ _
  refine ⟨ϑL, hL, (cancel_mono L.arrow).mp ?_⟩
  rw [Category.assoc, hL, ← Category.assoc, hL, Category.assoc, hϑ,
    Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- If the algebraic involution inverts a real point, its restriction to
the algebraic centralizer has compact real form and compact real fixed
subgroup whenever the original real form is compact.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem exists_compactRealForm_algebraicRealPointCentralizer
    (G : Grp (Over S)) [IsAffine G.X.left] (s : pt ⟶ G.X)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (hs : s ≫ ϑ.hom.hom = s⁻¹)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    let L := algebraicRealPointCentralizer G s
    let A : Grp (Over S) := L
    ∃ ϑL : A ⟶ A, ϑL ≫ L.arrow = L.arrow ≫ ϑ ∧ ϑL ≫ ϑL = 𝟙 A ∧
      ∃ θL : MulAut (pt ⟶ A.X), (∀ x, θL x = x ≫ ϑL.hom.hom) ∧
        (@IsCompact (points ℝ A.X.left ℂ) (complexPointsTopology A.X.left)
          {z | z ≫ ϑL.hom.hom = points.map ℝ A.X.left Complex.conjAe.toAlgHom z}) ∧
        CompactSpace (cartanFixedSubgroup θL) := by
  intro L A
  obtain ⟨ϑL, hι, hϑL⟩ := exists_involution_algebraicRealPointCentralizer G s ϑ hϑ hs
  let : IsClosedImmersion L.arrow.hom.hom.left :=
    isClosedSubgroupScheme_algebraicRealPointCentralizer G s
  let : IsAffine A.X.left := isAffine_of_isAffineHom L.arrow.hom.hom.left
  have hcomp := congrArg (fun r : A ⟶ G ↦ r.hom.hom) hι
  simp only [Grp.comp_hom_hom] at hcomp
  have hcL := isCompact_realForm_of_closedImmersion G.X.left L.arrow.hom.hom
    ϑ.hom.hom ϑL.hom.hom hcomp hc
  let e : A ≅ A := ⟨ϑL, ϑL, hϑL, hϑL⟩
  let θL : MulAut (pt ⟶ A.X) :=
    ((yonedaGrp.mapIso e).app (op pt)).groupIsoToMulEquiv
  have hr (x : pt ⟶ A.X) : θL x = x ≫ ϑL.hom.hom := rfl
  exact ⟨ϑL, hι, hϑL, θL, hr, hcL,
    cartanFixedSubgroup_compactSpace_of_compact_realForm A.X.left ϑL.hom.hom θL hr hcL⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- When the opposite parabolic intersection is the smooth algebraic
centralizer of an inverted point, the original compact intersection has
an embedded Lie structure induced by the smooth fixed subgroup of the Levi.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem exists_lieGroup_parabolic_compact_intersection
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    (P : Subgroup (pt ⟶ G.X)) (s : pt ⟶ G.X)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (hs : s ≫ ϑ.hom.hom = s⁻¹)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hOpp : borelThetaIntersection θ P = subgroupSchemePoints G (algebraicRealPointCentralizer G s) pt)
    (hL : Smooth (algebraicRealPointCentralizer G s : Grp (Over S)).X.hom) :
    let C := P ⊓ cartanFixedSubgroup θ
    ∃ (n : ℕ) (c : ChartedSpace (Fin n → ℝ) C),
      let := c
      LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ C ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Model G) ∞ C.subtype ∧
        ∀ x : C, Function.Injective (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Model G) C.subtype x) := by
  intro C
  let L := algebraicRealPointCentralizer G s
  let A : Grp (Over S) := L
  obtain ⟨ϑL, hι, hϑL⟩ := exists_involution_algebraicRealPointCentralizer G s ϑ hϑ hs
  let : Smooth A.X.hom := hL
  let : IsClosedImmersion L.arrow.hom.hom.left := isClosedSubgroupScheme_algebraicRealPointCentralizer G s
  let : IsAffine A.X.left := isAffine_of_isAffineHom L.arrow.hom.hom.left
  let F := equalizerSubobject ϑL (𝟙 A)
  let D : Grp (Over S) := F
  let : Smooth D.X.hom := smooth_equalizerSubobject_of_involutive A ϑL hϑL
  let : IsClosedImmersion F.arrow.hom.hom.left := isClosedSubgroupScheme_equalizer A ϑL (𝟙 A)
  let : IsAffine D.X.left := isAffine_of_isAffineHom F.arrow.hom.hom.left
  let q : D ⟶ G := F.arrow ≫ L.arrow
  let Q := realGroupHom q
  let J := realGroupHom L.arrow
  let : Mono L.arrow.hom.hom := (Grp.forget (Over S)).map_mono L.arrow
  have hJinj : Function.Injective J := fun x y h ↦ (cancel_mono L.arrow.hom.hom).mp h
  have hJθ (y : pt ⟶ A.X) : J (y ≫ ϑL.hom.hom) = θ (J y) := by
    rw [hreal]
    change (y ≫ ϑL.hom.hom) ≫ L.arrow.hom.hom = (y ≫ L.arrow.hom.hom) ≫ ϑ.hom.hom
    simp only [Category.assoc]
    congr 1
    exact congrArg (fun f : A ⟶ G ↦ f.hom.hom) hι
  have hLmem : (J.range : Subgroup (pt ⟶ G.X)) = borelThetaIntersection θ P := hOpp.symm
  have hRange : Q.range = C := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      let z : pt ⟶ A.X := y ≫ F.arrow.hom.hom
      have hz : z ∈ subgroupSchemePoints A F pt := ⟨y, rfl⟩
      have hfix : z ≫ ϑL.hom.hom = z := by
        simpa only [F, mem_subgroupSchemePoints_equalizer_iff, Grp.id_hom_hom, Category.comp_id] using hz
      have hQJ : Q y = J z := by
        change y ≫ (F.arrow ≫ L.arrow).hom.hom = (y ≫ F.arrow.hom.hom) ≫ L.arrow.hom.hom
        rw [Grp.comp_hom_hom, Category.assoc]
      have hMem : J z ∈ borelThetaIntersection θ P := by
        rw [← hLmem]
        exact ⟨z, rfl⟩
      rw [hQJ]
      refine ⟨hMem.1, (mem_cartanFixedSubgroup θ _).mpr ?_⟩
      rw [← hJθ, hfix]
    · rintro ⟨hxP, hxK⟩
      have hxθ : θ x = x := (mem_cartanFixedSubgroup θ x).mp hxK
      have hx : x ∈ borelThetaIntersection θ P := ⟨hxP, ⟨x, hxP, hxθ⟩⟩
      rw [← hLmem] at hx
      obtain ⟨z, rfl⟩ := hx
      have hz : z ∈ subgroupSchemePoints A F pt := by
        change z ∈ subgroupSchemePoints A (equalizerSubobject ϑL (𝟙 A)) pt
        rw [mem_subgroupSchemePoints_equalizer_iff, Grp.id_hom_hom, Category.comp_id]
        exact hJinj ((hJθ z).trans hxθ)
      obtain ⟨y, hy⟩ := (mem_subgroupSchemePoints_iff A F pt z).mp hz
      refine ⟨y, ?_⟩
      change y ≫ (F.arrow ≫ L.arrow).hom.hom = z ≫ L.arrow.hom.hom
      rw [Grp.comp_hom_hom, ← Category.assoc, hy]
  have hq : IsClosedImmersion q.hom.hom.left := by
    change IsClosedImmersion (F.arrow.hom.hom.left ≫ L.arrow.hom.hom.left)
    infer_instance
  exact hRange ▸ exists_lieGroup_realGroupHom_range q hq

/-- The inverse image of a subgroup under a subgroup inclusion is
topologically isomorphic to the intersection in the ambient group.

Blueprint: unitary_shimura.normalized_induction_stages
-/
def subgroupComapSubtypeInfEquiv {G : Type*} [Group G] [TopologicalSpace G]
    (B L : Subgroup G) : B.comap L.subtype ≃ₜ* ↥(B ⊓ L) :=
  { (MulEquiv.subgroupCongr (Subgroup.inf_subgroupOf_right B L).symm).trans
      (Subgroup.subgroupOfEquivOfLe inf_le_right) with
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

end Langlands.RealCoveringGroups

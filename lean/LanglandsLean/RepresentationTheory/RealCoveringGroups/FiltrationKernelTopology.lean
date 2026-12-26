import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationKernelGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentRealExponential
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointStructures

/-!
# Topology of the original unipotent projection kernel

The actual specialization equalizer embeds homeomorphically onto the
kernel of its real-point homomorphism. Its unipotent exponential proves
contractibility and the two connectedness properties. The algebraic
torus section identifies this with the original projection kernel.
-/

noncomputable section

open CategoryTheory.CartesianMonoidalCategory
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf
open Langlands.ReductiveGroups Langlands.Tori

namespace Langlands.RealCoveringGroups

/-!
## Specialization and the ambient identity component

A point of the original cocharacter filtration subgroup and its algebraic
specialization differ by a point of the original unipotent kernel. The real
points of that kernel are connected, so the two points have the same image
in the ambient component group.
-/

section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti
open scoped CategoryTheory.MonObj

set_option maxHeartbeats 1500000

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  RealGroupPoints.topologicalGroup

variable {G : Grp (Over S)} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
  [IsClosedImmersion f.hom.hom.left] (weights : Fin n → ℤ)
  (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
  (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
    subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f weights B)
  (c : Langlands.AlgebraicGeometry.𝔾ₘ R ⟶ G)
  (hc : ∀ u : ℝˣ,
    (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ weights i : ℝˣ) : ℝ)))

include hP hpoints hc

set_option backward.isDefEq.respectTransparency false in
/-- A point of the original filtration subgroup belongs to the ambient
identity component precisely when its specialization does.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem cocharacterFiltration_specialization_mem_identityComponent_iff
    (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S))) (hrr : r ≫ r = r)
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
      (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
      (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ P.arrow).hom.hom)) i k =
        if weights i = weights k then
          (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0)
    (x : pt ⟶ (P : Grp (Over S)).X) :
    x ≫ P.arrow.hom.hom ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) ↔
      x ≫ (r ≫ P.arrow).hom.hom ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) := by
  let K := (P : Grp (Over S))
  let U := equalizerSubobject r (0 : K ⟶ K)
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  obtain ⟨⟨hU, hunip⟩, _⟩ :=
    specializationKernel_isSmoothConnectedNormalUnipotentSubgroup
      f weights P hP hpoints c hc r hr
  let : IsClosedImmersion U.arrow.hom.hom.left := hU.1
  let : IsAffine (U : Grp (Over S)).X.left :=
    isAffine_of_isAffineHom (U.arrow.hom.hom.left ≫ P.arrow.hom.hom.left)
  let : Smooth (U : Grp (Over S)).X.hom := hU.2.1
  let := hU.2.toIsAlgebraicGroup
  let : SimplyConnectedSpace (pt ⟶ (U : Grp (Over S)).X) :=
    simplyConnectedSpace_realPoints_of_unipotent hunip
  let C := Subgroup.connectedComponentOfOne (pt ⟶ G.X)
  let i : (pt ⟶ K.X) →* (pt ⟶ G.X) :=
    ((yonedaGrp.map P.arrow).app (Opposite.op pt)).hom
  let rR : (pt ⟶ K.X) →* (pt ⟶ K.X) :=
    ((yonedaGrp.map r).app (Opposite.op pt)).hom
  have hrrR (y : pt ⟶ K.X) : rR (rR y) = rR y := by
    change (y ≫ r.hom.hom) ≫ r.hom.hom = y ≫ r.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, hrr]
  let w := x * (rR x)⁻¹
  have hwr : w ≫ r.hom.hom = 1 := by
    change rR (x * (rR x)⁻¹) = 1
    rw [map_mul, map_inv, hrrR, mul_inv_cancel]
  have hw0 : w ≫ (0 : K ⟶ K).hom.hom = 1 := by
    change w ≫ (toUnit _ ≫ η) = 1
    rw [comp_toUnit_assoc]
    rfl
  have hwU : w ∈ subgroupSchemePoints K U pt := by
    rw [mem_subgroupSchemePoints_equalizer_iff]
    exact hwr.trans hw0.symm
  obtain ⟨u, hu⟩ := (mem_subgroupSchemePoints_iff K U pt w).mp hwU
  let j : (pt ⟶ (U : Grp (Over S)).X) →* (pt ⟶ G.X) :=
    ((yonedaGrp.map (U.arrow ≫ P.arrow)).app (Opposite.op pt)).hom
  have hj : Continuous j := continuous_realPoints_postcomp (U.arrow ≫ P.arrow).hom.hom
  have huC : j u ∈ C := by
    have hu0 : u ∈ connectedComponent (1 : pt ⟶ (U : Grp (Over S)).X) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial
    have h := hj.mapsTo_connectedComponent 1 hu0
    rwa [map_one] at h
  have hju : j u = i w := by
    change u ≫ (U.arrow ≫ P.arrow).hom.hom = w ≫ P.arrow.hom.hom
    rw [Grp.comp_hom_hom, ← Category.assoc, hu]
  rw [hju] at huC
  have hprod : i w * i (rR x) = i x := by
    rw [← map_mul]
    exact congrArg i (inv_mul_cancel_right x (rR x))
  rw [Grp.comp_hom_hom, ← Category.assoc]
  change i x ∈ C ↔ i (rR x) ∈ C
  constructor
  · intro hx
    have h := C.mul_mem (C.inv_mem huC) hx
    rw [← hprod, inv_mul_cancel_left] at h
    exact h
  · intro hx
    exact hprod ▸ C.mul_mem huC hx

end

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti Topology
open scoped CategoryTheory.MonObj ContDiff Manifold

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)

open scoped RealGroupPoints
attribute [local instance] RealGroupPoints.topologicalGroup

set_option backward.isDefEq.respectTransparency false in
private theorem unipotent_realPoints_topology
    {Q : Grp (Over S)} [IsAffine Q.X.left] [Smooth Q.X.hom]
    (hQ : IsUnipotentAlgebraicGroup ℝ Q.X.left) :
    ContractibleSpace (pt ⟶ Q.X) ∧ SimplyConnectedSpace (pt ⟶ Q.X) ∧
      LocallyPathConnectedSpace (pt ⟶ Q.X) := by
  obtain ⟨n, f, hf⟩ := exists_closedImmersion_generalLinear (k := ℝ) Q.X.left
  let : IsClosedImmersion f.hom.hom.left := hf
  obtain ⟨log, hlog, hleft, hright⟩ := exists_smooth_logarithm_of_unipotent hQ f
  let e : Model Q ≃ₜ (pt ⟶ Q.X) := {
    toFun := lieGroupExp (I := Chart Q)
    invFun := log
    left_inv := hleft
    right_inv := hright
    continuous_toFun := contMDiff_lieGroupExp.continuous
    continuous_invFun := hlog.continuous }
  let : ContractibleSpace (pt ⟶ Q.X) := e.symm.contractibleSpace
  exact ⟨inferInstance, inferInstance, e.symm.isOpenEmbedding.locallyPathConnectedSpace⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
private theorem specialization_realPoint_kernel_topology
    (K : Grp (Over S)) [IsAffine K.X.left] (r : K ⟶ K)
    (hclosed : IsClosedSubgroupScheme K (equalizerSubobject r (0 : K ⟶ K)))
    [Smooth ((equalizerSubobject r (0 : K ⟶ K) : Grp (Over S)).X.hom)]
    [IsAffine (equalizerSubobject r (0 : K ⟶ K) : Grp (Over S)).X.left]
    (hunip : IsUnipotentAlgebraicGroup ℝ
      (equalizerSubobject r (0 : K ⟶ K) : Grp (Over S)).X.left) :
    let rR : (pt ⟶ K.X) →* (pt ⟶ K.X) := ((yonedaGrp.map r).app (op pt)).hom
    ContractibleSpace rR.ker ∧ SimplyConnectedSpace rR.ker ∧
      LocallyPathConnectedSpace rR.ker := by
  let U := equalizerSubobject r (0 : K ⟶ K)
  let Q : Grp (Over S) := U
  let : IsClosedImmersion U.arrow.hom.hom.left := hclosed
  let : IsAffine Q.X.left := isAffine_of_isAffineHom U.arrow.hom.hom.left
  let i : (pt ⟶ Q.X) →* (pt ⟶ K.X) := ((yonedaGrp.map U.arrow).app (op pt)).hom
  let rR : (pt ⟶ K.X) →* (pt ⟶ K.X) := ((yonedaGrp.map r).app (op pt)).hom
  have hi : IsClosedEmbedding i := isClosedEmbedding_realPoints_closedImmersion U.arrow.hom.hom
  have hRange : i.range = rR.ker := by
    ext x
    change x ∈ subgroupSchemePoints K U pt ↔ rR x = 1
    rw [mem_subgroupSchemePoints_equalizer_iff]
    have hz : x ≫ (0 : K ⟶ K).hom.hom = 1 := by
      change x ≫ (toUnit _ ≫ η) = 1
      rw [comp_toUnit_assoc]
      rfl
    rw [hz]
    rfl
  have hmem (u : pt ⟶ Q.X) : i u ∈ rR.ker := by
    rw [← hRange]
    exact ⟨u, rfl⟩
  let iKer : (pt ⟶ Q.X) →* rR.ker := i.codRestrict rR.ker hmem
  have hbij : Function.Bijective iKer := by
    refine ⟨fun x y h ↦ hi.injective (congrArg Subtype.val h), ?_⟩
    intro x
    have hx : (x : pt ⟶ K.X) ∈ i.range := hRange.symm ▸ x.property
    obtain ⟨u, hu⟩ := hx
    exact ⟨u, Subtype.ext hu⟩
  let e : (pt ⟶ Q.X) ≃ₜ rR.ker :=
    (Equiv.ofBijective iKer hbij).toHomeomorphOfIsInducing
      (hi.toIsEmbedding.codRestrict (rR.ker : Set (pt ⟶ K.X)) hmem).isInducing
  obtain ⟨hc, hs, hl⟩ := unipotent_realPoints_topology (Q := Q) hunip
  let : ContractibleSpace (pt ⟶ Q.X) := hc
  let : SimplyConnectedSpace (pt ⟶ Q.X) := hs
  let : LocallyPathConnectedSpace (pt ⟶ Q.X) := hl
  exact ⟨e.symm.contractibleSpace, e.symm.toHomotopyEquiv.simplyConnectedSpace,
    e.symm.isOpenEmbedding.locallyPathConnectedSpace⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The kernel of the original algebraic filtration projection is
contractible, simply connected and locally path connected. Its specialization
kernel and its original real-point inclusion are used in the proof.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem cocharacterFiltration_projection_ker_topology
    {G : Grp (Over S)} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion f.hom.hom.left] (weights : Fin n → ℤ)
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (D : Type) [CommRing D] [Algebra ℝ D],
      subgroupSchemePoints G P (specOver ℝ D) = cocharacterFiltrationAlgebraPoints f weights D)
    (c : 𝔾ₘ RR ⟶ G)
    (hc : ∀ u : ℝˣ,
      (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ weights i : ℝˣ) : ℝ)))
    (T : Grp (Over S)) (s : T ⟶ (P : Grp (Over S))) (p : (P : Grp (Over S)) ⟶ T)
    (hsp : s ≫ p = 𝟙 T)
    (hr : ∀ (D : Type) [CommRing D] [Algebra ℝ D]
      (x : specOver ℝ D ⟶ (P : Grp (Over S)).X) (i k : Fin n),
      (generalLinearPointHom G.X.left n D f (x ≫ ((p ≫ s) ≫ P.arrow).hom.hom)) i k =
        if weights i = weights k then
          (generalLinearPointHom G.X.left n D f (x ≫ P.arrow.hom.hom)) i k else 0) :
    let pR : (pt ⟶ (P : Grp (Over S)).X) →* (pt ⟶ T.X) :=
      ((yonedaGrp.map p).app (op pt)).hom
    ContractibleSpace pR.ker ∧ SimplyConnectedSpace pR.ker ∧
      LocallyPathConnectedSpace pR.ker := by
  dsimp only
  let K : Grp (Over S) := P
  let U := equalizerSubobject (p ≫ s) (0 : K ⟶ K)
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine K.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  obtain ⟨⟨hU, hunip⟩, _⟩ :=
    specializationKernel_isSmoothConnectedNormalUnipotentSubgroup
      f weights P hP hpoints c hc (p ≫ s) hr
  let : Smooth (U : Grp (Over S)).X.hom := hU.2.1
  let : IsClosedImmersion U.arrow.hom.hom.left := hU.1
  let : IsAffine (U : Grp (Over S)).X.left := isAffine_of_isAffineHom U.arrow.hom.hom.left
  let pR : (pt ⟶ K.X) →* (pt ⟶ T.X) := ((yonedaGrp.map p).app (op pt)).hom
  let sR : (pt ⟶ T.X) →* (pt ⟶ K.X) := ((yonedaGrp.map s).app (op pt)).hom
  let rR : (pt ⟶ K.X) →* (pt ⟶ K.X) :=
    ((yonedaGrp.map (p ≫ s)).app (op pt)).hom
  have hleft (x : pt ⟶ T.X) : pR (sR x) = x := by
    change (x ≫ s.hom.hom) ≫ p.hom.hom = x
    rw [Category.assoc, ← Grp.comp_hom_hom, hsp]
    rfl
  have hsR : Function.Injective sR := Function.LeftInverse.injective hleft
  have hR : sR.comp pR = rR := by
    apply MonoidHom.ext
    intro x
    change (x ≫ p.hom.hom) ≫ s.hom.hom = x ≫ (p ≫ s).hom.hom
    rw [Grp.comp_hom_hom, Category.assoc]
  have htop := specialization_realPoint_kernel_topology K (p ≫ s) hU.1 hunip
  change ContractibleSpace rR.ker ∧ SimplyConnectedSpace rR.ker ∧
    LocallyPathConnectedSpace rR.ker at htop
  rw [← hR, MonoidHom.ker_comp_of_injective pR sR hsR] at htop
  exact htop

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationKernelGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentRealExponential
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Specialization and the ambient identity component

A point of the original cocharacter filtration subgroup and its algebraic
specialization differ by a point of the original unipotent kernel. The real
points of that kernel are connected, so the two points have the same image
in the ambient component group.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.CartesianMonoidalCategory
open TauCeti
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf
open Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

set_option maxHeartbeats 1500000

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ

local instance filtrationComponentsOver (T : Grp (Over S)) : T.X.left.Over S := ⟨T.X.hom⟩
local instance filtrationComponentsGrpObj (T : Grp (Over S)) :
    GrpObj (T.X.left.asOver S) := T.grp
local instance filtrationComponentsTopology (T : Grp (Over S)) :
    TopologicalSpace (pt ⟶ T.X) := realPointsTopology T.X.left
local instance filtrationComponentsTopologicalGroup (T : Grp (Over S)) [IsAffine T.X.left] :
    IsTopologicalGroup (pt ⟶ T.X) := realPoints_isTopologicalGroup (G := T.X.left)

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

set_option backward.isDefEq.respectTransparency false in
/-- The actual algebraic specialization can be chosen idempotent and
preserving membership in the identity component of the ambient real group.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_cocharacterFiltration_retraction_identityComponent :
    ∃ r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)), r ≫ r = r ∧
      (∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
        (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ P.arrow).hom.hom)) i k =
          if weights i = weights k then
            (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0) ∧
      ∀ x : pt ⟶ (P : Grp (Over S)).X,
        x ≫ P.arrow.hom.hom ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) ↔
          x ≫ (r ≫ P.arrow).hom.hom ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) := by
  obtain ⟨r, hrr, hr⟩ :=
    exists_cocharacterFiltrationSchemeRetraction f weights P hP hpoints c hc
  exact ⟨r, hrr, hr,
    cocharacterFiltration_specialization_mem_identityComponent_iff
      f weights P hP hpoints c hc r hrr hr⟩

end Langlands.RealCoveringGroups

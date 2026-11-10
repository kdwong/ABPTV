import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicTorusRestriction
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Cartan factors in the original real split torus

The original real points factor uniquely into the subgroup of elements whose
square is one and the identity component. The factor maps are continuous group
homomorphisms. This supplies the finite Cartan projection on the torus itself.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Topology ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option maxHeartbeats 1200000

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

local instance cartanFactorsOver (T : Grp (Over (Spec R))) : T.X.left.Over (Spec R) :=
  ⟨T.X.hom⟩
local instance cartanFactorsGrpObj (T : Grp (Over (Spec R))) :
    GrpObj (T.X.left.asOver (Spec R)) := T.grp
local instance cartanFactorsTopology (T : Grp (Over (Spec R))) :
    TopologicalSpace (S ⟶ T.X) := realPointsTopology T.X.left
local instance cartanFactorsTopologicalGroup (T : Grp (Over (Spec R))) [IsAffine T.X.left] :
    IsTopologicalGroup (S ⟶ T.X) := realPoints_isTopologicalGroup (G := T.X.left)
local instance cartanFactorsCharts (T : Grp (Over (Spec R))) [IsAffine T.X.left]
    [Smooth (T.X.left ↘ Spec R)] :
    ChartedSpace (Fin (realPointsDimension T.X.left) → ℝ) (S ⟶ T.X) :=
  realPointsChartedSpace T.X.left
local instance cartanFactorsLieGroup (T : Grp (Over (Spec R))) [IsAffine T.X.left]
    [Smooth (T.X.left ↘ Spec R)] :
    LieGroup 𝓘(ℝ, Fin (realPointsDimension T.X.left) → ℝ) ∞ (S ⟶ T.X) :=
  realPoints_lieGroup T.X.left

variable (T : Grp (Over (Spec R))) (hT : IsSplitTorus ℝ T)
  [IsAffine T.X.left] [Smooth (T.X.left ↘ Spec R)]

include hT

set_option backward.isDefEq.respectTransparency false in
omit [Smooth (T.X.left ↘ Spec R)] in
private theorem existsUnique_cartan_factors
    (M : Subgroup (S ⟶ T.X)) (hM : ∀ x, x ∈ M ↔ x ^ 2 = 1) (t : S ⟶ T.X) :
    ∃! p : M × Subgroup.connectedComponentOfOne (S ⟶ T.X),
      (p.1 : S ⟶ T.X) * (p.2 : S ⟶ T.X) = t := by
  let : CommGroup (S ⟶ T.X) :=
    { (inferInstance : Group (S ⟶ T.X)) with mul_comm := realPoints_mul_comm T hT }
  let C := Subgroup.connectedComponentOfOne (S ⟶ T.X)
  obtain ⟨c, hc, hzero, hone, hadd⟩ := square_exists_oneParameter T hT t
  have ha : c (1 / 2) ∈ C := by
    have h := hc.mapsTo_connectedComponent (0 : ℝ)
      (show (1 / 2 : ℝ) ∈ connectedComponent 0 by
        rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
    rwa [hzero] at h
  have hasq : c (1 / 2) ^ 2 = t ^ 2 := by
    rw [pow_two, ← hadd, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, hone]
  have hm : t * (c (1 / 2))⁻¹ ∈ M := by
    rw [hM, mul_pow, inv_pow, hasq, mul_inv_cancel]
  let p : M × C := (⟨t * (c (1 / 2))⁻¹, hm⟩, ⟨c (1 / 2), ha⟩)
  have hp : (p.1 : S ⟶ T.X) * (p.2 : S ⟶ T.X) = t := by
    exact inv_mul_cancel_right t (c (1 / 2))
  refine ⟨p, hp, ?_⟩
  intro q hq
  have hsq (r : M × C)
      (hr : (r.1 : S ⟶ T.X) * (r.2 : S ⟶ T.X) = t) :
      (r.2 : S ⟶ T.X) ^ 2 = t ^ 2 := by
    rw [← hr, mul_pow, (hM _).mp r.1.property, one_mul]
  have hd : (q.2 : S ⟶ T.X) * (p.2 : S ⟶ T.X)⁻¹ = 1 := by
    apply eq_one_of_mem_connectedComponent_one_and_sq_eq_one T hT
    · exact C.mul_mem q.2.property (C.inv_mem p.2.property)
    · rw [mul_pow, inv_pow, hsq q hq, hsq p hp, mul_inv_cancel]
  have haeq : q.2 = p.2 := Subtype.ext (mul_inv_eq_one.mp hd)
  apply Prod.ext
  · apply Subtype.ext
    apply mul_right_cancel (b := (p.2 : S ⟶ T.X))
    simpa only [haeq] using hq.trans hp.symm
  · exact haeq

set_option backward.isDefEq.respectTransparency false in
/-- The original torus is the direct product of its square-one subgroup and
its identity component, with continuous factor homomorphisms.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_continuous_splitTorus_cartan_factors
    (M : Subgroup (S ⟶ T.X)) (hM : ∀ x, x ∈ M ↔ x ^ 2 = 1) :
    ∃ m : (S ⟶ T.X) →* M,
      ∃ a : (S ⟶ T.X) →* Subgroup.connectedComponentOfOne (S ⟶ T.X),
        Continuous m ∧ Continuous a ∧
        (∀ t, (m t : S ⟶ T.X) * (a t : S ⟶ T.X) = t) ∧
        (∀ t ∈ Subgroup.connectedComponentOfOne (S ⟶ T.X), m t = 1) ∧
        (∀ t : M, m t = t) := by
  classical
  let : CommGroup (S ⟶ T.X) :=
    { (inferInstance : Group (S ⟶ T.X)) with mul_comm := realPoints_mul_comm T hT }
  let C := Subgroup.connectedComponentOfOne (S ⟶ T.X)
  let f (t : S ⟶ T.X) := (existsUnique_cartan_factors T hT M hM t).choose
  have hf (t : S ⟶ T.X) : (f t).1.val * (f t).2.val = t :=
    (existsUnique_cartan_factors T hT M hM t).choose_spec.1
  have hu (t : S ⟶ T.X) (p : M × C)
      (hp : p.1.val * p.2.val = t) : p = f t :=
    (existsUnique_cartan_factors T hT M hM t).choose_spec.2 p hp
  have hfone : f 1 = 1 := (hu 1 1 (by exact one_mul 1)).symm
  have hfmul (x y : S ⟶ T.X) : f (x * y) = f x * f y := by
    symm
    apply hu
    change ((f x).1.val * (f y).1.val) * ((f x).2.val * (f y).2.val) = x * y
    rw [mul_mul_mul_comm, hf, hf]
  let F : (S ⟶ T.X) →* M × C :=
    { toFun := f, map_one' := hfone, map_mul' := hfmul }
  let m := (MonoidHom.fst M C).comp F
  let a := (MonoidHom.snd M C).comp F
  have hpos (t : S ⟶ T.X) (ht : t ∈ C) : m t = 1 := by
    have h := hu t (1, ⟨t, ht⟩) (one_mul t)
    exact (congrArg Prod.fst h).symm
  let : LocallyConnectedSpace (S ⟶ T.X) :=
    ChartedSpace.locallyConnectedSpace (Fin (realPointsDimension T.X.left) → ℝ) _
  have hopen : IsOpen (C : Set (S ⟶ T.X)) := isOpen_connectedComponent
  have hmc : Continuous m := by
    apply continuous_of_continuousAt_one m
    apply (continuousAt_const : ContinuousAt (fun _ : S ⟶ T.X ↦ (1 : M)) 1).congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds C.one_mem] with t ht
    exact hpos t ht
  have hav (t : S ⟶ T.X) : (a t : S ⟶ T.X) = (m t : S ⟶ T.X)⁻¹ * t := by
    exact eq_inv_mul_iff_mul_eq.mpr (hf t)
  have hac : Continuous a := by
    apply Continuous.subtype_mk
    change Continuous (fun t ↦ (a t : S ⟶ T.X))
    have he : (fun t ↦ (a t : S ⟶ T.X)) = fun t ↦ (m t : S ⟶ T.X)⁻¹ * t :=
      funext hav
    rw [he]
    exact (continuous_subtype_val.comp hmc).inv.mul continuous_id
  refine ⟨m, a, hmc, hac, hf, hpos, ?_⟩
  intro t
  have h := hu t (t, 1) (mul_one t.val)
  exact (congrArg Prod.fst h).symm

end Langlands.RealCoveringGroups

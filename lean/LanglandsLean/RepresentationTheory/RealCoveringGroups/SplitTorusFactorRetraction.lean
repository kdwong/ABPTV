import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointTopology
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusRealPoints
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Retraction and component consequences of the split torus factorization

The square-one factor of the prescribed torus projection restricts to the
identity on the original compact Cartan. The kernel belongs to the ambient
identity component when specialization preserves that component.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

set_option maxHeartbeats 1400000

local notation "R" => CommRingCat.of ℝ
local notation "pt" => specOver ℝ ℝ

abbrev factorRetractionOver := fun T ↦ @RealGroupPoints.over T
abbrev factorRetractionGrpObj := fun T ↦ @RealGroupPoints.groupObject T
abbrev factorRetractionTopology := fun T ↦ @RealGroupPoints.topology T
attribute [local instance] factorRetractionOver factorRetractionGrpObj factorRetractionTopology

set_option backward.isDefEq.respectTransparency false in
/-- A compact square-one factor in a prescribed split torus factorization
is the identity on the original compact Cartan whenever the inducing
projection is the identity there.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem retraction_of_splitTorus_factorization
    (T : Grp (Over (Spec R))) (hT : IsSplitTorus ℝ T)
    {G B : Type*} [Group G] [Group B] (M : Subgroup G)
    (j : (pt ⟶ T.X) →* G) (hj : Function.Injective j)
    (hM : ∀ x : M, (x : G) ^ 2 = 1) (hMr : M ≤ j.range)
    (p : B →* (pt ⟶ T.X)) (i : M →* B) (hpi : ∀ x : M, j (p (i x)) = (x : G))
    (m : B →* M) (a : B → (pt ⟶ T.X))
    (ha : ∀ b, a b ∈ connectedComponent (1 : pt ⟶ T.X))
    (hfactor : ∀ b, (m b : G) * j (a b) = j (p b)) :
    ∀ x : M, m (i x) = x := by
  intro x
  have hf : (m (i x) : G) * j (a (i x)) = (x : G) :=
    (hfactor (i x)).trans (hpi x)
  have hcomm : Commute (m (i x) : G) (x : G) := by
    obtain ⟨t, ht⟩ := hMr (m (i x)).property
    obtain ⟨u, hu⟩ := hMr x.property
    rw [← ht, ← hu]
    exact (show Commute t u from realPoints_mul_comm T hT t u).map j
  have he : j (a (i x)) = (m (i x) : G)⁻¹ * (x : G) :=
    eq_inv_mul_iff_mul_eq.mpr hf
  have hs : j (a (i x)) ^ 2 = 1 := by
    rw [he, hcomm.inv_left.mul_pow, inv_pow, hM, hM, inv_one, one_mul]
  have hs' : a (i x) ^ 2 = 1 := by
    apply hj
    rw [map_pow, hs, map_one]
  have ha1 : a (i x) = 1 :=
    eq_one_of_mem_connectedComponent_one_and_sq_eq_one T hT (ha (i x)) hs'
  apply Subtype.ext
  simpa only [ha1, map_one, mul_one] using hf

set_option backward.isDefEq.respectTransparency false in
/-- The kernel of the finite factor lies in the original ambient identity
component if the inducing projection preserves ambient components and the
other factor lies in the identity component of the original split torus.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem kernel_le_identityComponent_of_splitTorus_factorization
    (T : Grp (Over (Spec R)))
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (B M : Subgroup G) (j : (pt ⟶ T.X) →* G) (hj : Continuous j)
    (p : B →* (pt ⟶ T.X)) (m : B →* M) (a : B → (pt ⟶ T.X))
    (ha : ∀ b, a b ∈ connectedComponent (1 : pt ⟶ T.X))
    (hfactor : ∀ b, (m b : G) * j (a b) = j (p b))
    (hcomp : ∀ b : B,
      (b : G) ∈ Subgroup.connectedComponentOfOne G ↔
        j (p b) ∈ Subgroup.connectedComponentOfOne G) :
    m.ker.map B.subtype ≤ Subgroup.connectedComponentOfOne G := by
  rintro _ ⟨b, hb, rfl⟩
  apply (hcomp b).mpr
  have hpos := hj.mapsTo_connectedComponent (1 : pt ⟶ T.X) (ha b)
  rw [map_one] at hpos
  have hm : m b = 1 := hb
  have h := hfactor b
  rw [hm, Subgroup.coe_one, one_mul] at h
  rw [← h]
  exact hpos

end Langlands.RealCoveringGroups

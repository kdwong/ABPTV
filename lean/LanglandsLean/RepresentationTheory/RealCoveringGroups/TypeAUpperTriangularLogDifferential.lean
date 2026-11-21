import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAUpperTriangularLieGroup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The differential of the type A split logarithm -/

noncomputable section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator LieGroup

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "M" => Matrix J J ℝ
local notation "G" => Matrix.GeneralLinearGroup J ℝ
local notation "B" => typeAUpperTriangularSubgroup J
local notation "A" => Matrix.blockTriangularSubalgebra ℝ ℝ (id : J → J)
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "Iᵦ" => 𝓘(ℝ, ↥A)
local notation "Iₐ" => 𝓘(ℝ, J → ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- The coordinatewise diagonal logarithm on the original Borel is smooth.

Blueprint: unitary_shimura.type_a_upper_triangular_log_differential
-/
theorem contMDiff_typeAUpperTriangularLog :
    let := typeAUpperTriangularChartedSpace (J := J)
    ContMDiff Iᵦ Iₐ ∞ (fun b : B ↦ (typeAUpperTriangularLog b).toAdd) := by
  let := typeAUpperTriangularChartedSpace (J := J)
  have hval : ContMDiff Iᵦ Iₘ ∞ (fun b : B ↦ b.val.val) :=
    Units.contMDiff_val.comp contMDiff_typeAUpperTriangular_subtype
  apply contMDiff_pi_space.mpr
  intro i b
  let e : M →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i i).toContinuousLinearMap
  have he : ContMDiffAt Iᵦ 𝓘(ℝ, ℝ) ∞ (fun u : B ↦ e u.val.val) b :=
    e.contDiff.contMDiff.contMDiffAt.comp b hval.contMDiffAt
  have hdet := GeneralLinearGroup.det_ne_zero b.val
  rw [Matrix.det_of_isUpperTriangular (show b.val.val.IsUpperTriangular from b.property)] at hdet
  have hn : e b.val.val ≠ 0 := (Finset.prod_ne_zero_iff.mp hdet) i (Finset.mem_univ i)
  exact (Real.contDiffAt_log.mpr hn).contMDiffAt.comp b he

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- In real matrix tangent coordinates the split logarithm has the
diagonal projection as its differential at the identity.

Blueprint: unitary_shimura.type_a_upper_triangular_log_differential
-/
theorem mfderiv_typeAUpperTriangularLog_apply :
    let := typeAUpperTriangularChartedSpace (J := J)
    ∀ (Y : TangentSpace Iᵦ (1 : B)) (i : J),
      mfderiv Iᵦ Iₐ (fun b : B ↦ (typeAUpperTriangularLog b).toAdd) 1 Y i =
        (LieGroups.lieAlgebraModelEquiv (I := Iₘ)
          (mfderiv Iᵦ Iₘ ((B).subtype : B → G) 1 Y) : M) i i := by
  intro atlas Y i
  let := atlas
  let u : B → M := fun b ↦ b.val.val
  let e (i : J) : M →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i i).toContinuousLinearMap
  let D := ContinuousLinearMap.pi e
  let L (X : M) : J → ℝ := fun i ↦ Real.log (X i i)
  have hι := contMDiff_typeAUpperTriangular_subtype (J := J)
  have hval : ContMDiff Iₘ Iₘ ∞ (Units.val : G → M) := Units.contMDiff_val
  have hu : ContMDiff Iᵦ Iₘ ∞ u := hval.comp hι
  have hL : HasFDerivAt L D (1 : M) := by
    apply hasFDerivAt_pi'.mpr
    intro j
    change HasFDerivAt (fun X ↦ Real.log (e j X)) (e j) (1 : M)
    have hj : e j (1 : M) = 1 := Matrix.one_apply_eq j
    have he := (e j).hasFDerivAt (x := (1 : M))
    simpa only [hj, inv_one, one_smul] using he.log (hj.trans_ne one_ne_zero)
  have hchain := mfderiv_comp_apply_of_eq (f := u) (g := L) (x := (1 : B))
    hL.hasMFDerivAt.mdifferentiableAt (hu.mdifferentiableAt (by simp)) rfl Y
  rw [hL.hasMFDerivAt.mfderiv] at hchain
  have hmatrix := mfderiv_comp_apply_of_eq (f := ((B).subtype : B → G)) (g := Units.val)
    (x := (1 : B)) (hval.mdifferentiableAt (by simp)) (hι.mdifferentiableAt (by simp)) rfl Y
  change mfderiv Iᵦ Iₘ u 1 Y =
    mfderiv Iₘ Iₘ (Units.val : G → M) 1 (mfderiv Iᵦ Iₘ ((B).subtype : B → G) 1 Y) at hmatrix
  rw [← LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val] at hmatrix
  exact (congrFun hchain i).trans (congrArg (e i) hmatrix)

end Langlands.RealCoveringGroups

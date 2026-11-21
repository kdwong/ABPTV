import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealMatrixRestrictionDeterminant
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialLocal
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLieStructure
import LieGroups.ConnectedSubgroup

/-! # A regular determinant from a restricted Lie representation -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry LieGroups Matrix
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "RP" G:arg => (S ⟶ (Grp.X G))
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

local instance centralDetOver (G : Grp (Over (Spec R))) : G.X.left.Over (Spec R) :=
  ⟨G.X.hom⟩

local instance centralDetGrp (G : Grp (Over (Spec R))) : GrpObj (G.X.left.asOver (Spec R)) :=
  G.grp

local instance centralDetTopology (G : Grp (Over (Spec R))) : TopologicalSpace (RP G) :=
  realPointsTopology G.X.left

local instance centralDetSmooth (G : Grp (Over (Spec R))) [h : Smooth G.X.hom] :
    Smooth (G.X.left ↘ Spec R) := h

local instance centralDetCharts (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (RP G) :=
  realPointsChartedSpace G.X.left

local instance centralDetLieGroup (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : LieGroup (Chart G) ∞ (RP G) :=
  realPoints_lieGroup G.X.left

local instance centralDetT2 (G : Grp (Over (Spec R))) [IsAffine G.X.left] :
    T2Space (RP G) := realPoints_t2Space G.X.left

local instance centralDetRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

attribute [local instance] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
private def determinantOneIntertwinerSubgroup
    {K : Type*} [Group K] {n m : ℕ}
    (r : K →* (Matrix (Fin n) (Fin n) ℝ)ˣ) (U : Matrix (Fin n) (Fin m) ℝ) :
    Subgroup K :=
    { carrier := {x | ∃ B : Matrix (Fin m) (Fin m) ℝ, (r x : Matrix (Fin n) (Fin n) ℝ) * U = U * B ∧ B.det = 1}
      one_mem' := by
        refine ⟨1, ?_, Matrix.det_one⟩
        rw [map_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
      mul_mem' := by
        rintro x y ⟨B, hB, hBdet⟩ ⟨C, hC, hCdet⟩
        refine ⟨B * C, ?_, by rw [Matrix.det_mul, hBdet, hCdet, one_mul]⟩
        rw [map_mul, Units.val_mul, Matrix.mul_assoc, hC, ← Matrix.mul_assoc, hB, Matrix.mul_assoc]
      inv_mem' := by
        rintro x ⟨B, hB, hBdet⟩
        let B' : (Matrix (Fin m) (Fin m) ℝ)ˣ :=
          Matrix.GeneralLinearGroup.mkOfDetNeZero B (by rw [hBdet]; exact one_ne_zero)
        let C : Matrix (Fin m) (Fin m) ℝ := B'.inv
        have hright : B * C = 1 := B'.val_inv
        refine ⟨C, ?_, ?_⟩
        · have hleft : (↑((r x)⁻¹) : Matrix (Fin n) (Fin n) ℝ) * (r x : Matrix (Fin n) (Fin n) ℝ) = 1 := (r x).inv_val
          have hU : (↑((r x)⁻¹) : Matrix (Fin n) (Fin n) ℝ) * (U * B) = U := by
            rw [← hB, ← Matrix.mul_assoc, hleft, Matrix.one_mul]
          have he := congrArg (fun T : Matrix (Fin n) (Fin m) ℝ ↦
            T * C) hU
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hright, Matrix.mul_one] at he
          simpa only [map_inv] using he
        · have h := Matrix.det_mul B C
          rw [hright, Matrix.det_one, hBdet, one_mul] at h
          exact h.symm }

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- A restricted infinitesimal matrix representation with trace zero on the
derived algebra and nonzero trace on a vector gives a regular function
vanishing on the connected derived subgroup and separating that vector.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_regularFunction_of_matrixRestriction
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    {n m : ℕ}
    (f : G ⟶ TauCeti.GeneralLinear.groupScheme ℝ n)
    (hr : ContMDiff (Chart G) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
      (show RP G →* (Matrix (Fin n) (Fin n) ℝ)ˣ from generalLinearRealPointHom G.X.left n f))
    (P : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin n) (Fin m) ℝ)
    (D : Tangent G →ₗ⁅ℝ⁆ Matrix (Fin m) (Fin m) ℝ)
    (Z : Tangent G)
    (hPU : P * U = 1)
    (hinter : ∀ X, (unitsLieAlgebraEquiv (A := Matrix (Fin n) (Fin n) ℝ)
      (homLieHom (show RP G →* (Matrix (Fin n) (Fin n) ℝ)ˣ from
        generalLinearRealPointHom G.X.left n f) hr X)) * U = U * D X)
    (htr : ∀ X ∈ LieAlgebra.derivedSeries ℝ (Tangent G) 1, (D X).trace = 0)
    (hsep : (D Z).trace ≠ 0) :
    ∃ b : Γ(G.X.left, ⊤),
      (∀ x ∈ lieSubalgebraSubgroup
          (LieAlgebra.derivedSeries ℝ (Tangent G) 1).toLieSubalgebra,
        realPointsEvaluation G.X.left x b = 0) ∧
      mvfderiv (Chart G) (fun x : RP G ↦ realPointsEvaluation G.X.left x b) 1 Z ≠ 0 := by
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let r : RP G →* Mˣ := generalLinearRealPointHom G.X.left n f
  let d := (unitsLieAlgebraEquiv (A := M)).toLieHom.comp (homLieHom r hr)
  change ∀ X, d X * U = U * D X at hinter
  obtain ⟨b, hb⟩ := exists_evaluation_compressed_matrix_det_sub_one G.X.left f P U
  have hexp (X : Tangent G) (t : ℝ) :
      (r (lieGroupExp (I := Chart G) (t • X)) : M) = NormedSpace.exp (t • d X) := by
    rw [lieGroupExp_naturality r hr, units_val_lieGroupExp]
    change NormedSpace.exp (d (t • X)) = _
    rw [map_smul]
  have hline (X : Tangent G) (t : ℝ) :
      P * (r (lieGroupExp (I := Chart G) (t • X)) : M) * U =
        NormedSpace.exp (t • D X) := by
    have ht : (t • d X) * U = U * (t • D X) := by
      calc
        _ = t • (d X * U) := Matrix.smul_mul t (d X) U
        _ = t • (U * D X) := congrArg (fun B : Matrix (Fin n) (Fin m) ℝ ↦ t • B) (hinter X)
        _ = _ := (Matrix.mul_smul U t (D X)).symm
    rw [hexp, Matrix.mul_assoc, matrix_exp_mul_eq_mul_exp_of_mul_eq _ _ _ ht,
      ← Matrix.mul_assoc, hPU, Matrix.one_mul]
  let H := determinantOneIntertwinerSubgroup r U
  have hsub : lieSubalgebraSubgroup
      (LieAlgebra.derivedSeries ℝ (Tangent G) 1).toLieSubalgebra ≤ H := by
    apply (lieSubalgebraSubgroup_le_iff _ H).mpr
    intro X hX
    change ∃ B : Matrix (Fin m) (Fin m) ℝ, (r (lieExp X) : M) * U = U * B ∧ B.det = 1
    rw [← lieGroupExp_eq_lieExp, ← one_smul ℝ X, hexp, one_smul]
    exact ⟨NormedSpace.exp (D X), matrix_exp_mul_eq_mul_exp_of_mul_eq _ _ _ (hinter X),
      by rw [← one_smul ℝ (D X), realMatrix_det_exp_smul, htr X hX, mul_zero, Real.exp_zero]⟩
  refine ⟨b, ?_, ?_⟩
  · intro x hx
    obtain ⟨B, hB, hBdet⟩ := hsub hx
    rw [hb]
    change (P * (r x : M) * U).det - 1 = 0
    rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hPU, Matrix.one_mul, hBdet, sub_self]
  · let c (t : ℝ) := lieGroupExp (I := Chart G) (t • Z)
    have hc : c 0 = 1 := by simp [c, lieGroupExp_zero]
    have hval (t : ℝ) : realPointsEvaluation G.X.left (c t) b =
        Real.exp (t * (D Z).trace) - 1 := by
      rw [hb]
      change (P * (r (lieGroupExp (I := Chart G) (t • Z)) : M) * U).det - 1 = _
      rw [hline, realMatrix_det_exp_smul]
    have hderiv := ((Real.hasDerivAt_exp (0 * (D Z).trace)).comp 0
      ((hasDerivAt_id (0 : ℝ)).mul_const (D Z).trace)).sub_const 1
    have hderiv' : HasDerivAt (fun t ↦ realPointsEvaluation G.X.left (c t) b) (D Z).trace 0 := by
      simpa only [Function.comp_def, id_eq, zero_mul, Real.exp_zero, one_mul, hval] using hderiv
    have hchain :
        mvfderiv 𝓘(ℝ, ℝ) (fun t ↦ realPointsEvaluation G.X.left (c t) b) 0 (1 : ℝ) =
          mvfderiv (Chart G) (fun x : RP G ↦ realPointsEvaluation G.X.left x b) 1 Z := by
      let F (x : RP G) := realPointsEvaluation G.X.left x b
      have hF : ContMDiff (Chart G) 𝓘(ℝ, ℝ) ∞ F := contMDiff_realPointsEvaluation G.X.left b
      have hcs : ContMDiff 𝓘(ℝ, ℝ) (Chart G) ∞ c := contMDiff_lieGroupExp_smul Z
      have h := mvfderiv_comp_apply_of_eq (0 : ℝ)
        (hF.mdifferentiableAt (by simp)) (hcs.mdifferentiableAt (by simp)) hc (1 : ℝ)
      have hd : mfderiv 𝓘(ℝ, ℝ) (Chart G) c 0 (1 : ℝ) = Z :=
        mfderiv_lieGroupExp_smul_zero Z
      rw [hd] at h
      exact h
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t ↦ realPointsEvaluation G.X.left (c t) b) 0 (1 : ℝ) = _ at hchain
    rw [mfderiv_eq_fderiv, hderiv'.hasFDerivAt.fderiv] at hchain
    exact fun h ↦ hsep ((ContinuousLinearMap.toSpanSingleton_apply_one ℝ (D Z).trace).symm.trans
      (hchain.trans h))


end Langlands.RealCoveringGroups

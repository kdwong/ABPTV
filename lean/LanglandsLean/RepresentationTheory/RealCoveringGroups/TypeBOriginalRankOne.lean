import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRankOneSL2
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverHomomorphism
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.StronglyOrthogonalRotations
import LieGroups.GraphIntegrationLocalDiffeomorph
import TauCeti.Geometry.Lie.AutomaticSmoothness
/-! The original rank-one group and its connected double cover. -/
noncomputable section
open LieAlgebra LieAlgebra.Orthogonal Matrix Module RealCoveringGroup
open scoped ContDiff Manifold
namespace Langlands.RealCoveringGroups
attribute [local instance] LieRing.ofAssociativeRing
private local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩
/-- The rank-one matrix Lie algebra of type B has dimension at most three. -/
theorem typeB_finrank_le_three_rank_one : Module.finrank ℝ (typeB (Fin 1) ℝ) ≤ 3 := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num); let U := Unit ⊕ Fin 1
  let I := U ⊕ Fin 1; let D : Matrix I I ℝ := indefiniteDiagonal U (Fin 1) ℝ
  let L := so' U (Fin 1) ℝ; let e : I ≃ Fin 3 := Fintype.equivOfCardEq (by simp [I, U])
  let B : L →ₗ[ℝ] Matrix I I ℝ := (LinearMap.mulLeft ℝ D).comp L.incl.toLinearMap
  have hDTranspose : Dᵀ = D := Matrix.diagonal_transpose _
  have hD : D * D = 1 := by
    let d : I → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
    change Matrix.diagonal d * Matrix.diagonal d = 1
    rw [Matrix.diagonal_mul_diagonal]
    have hd : (fun i ↦ d i * d i) = (fun _ ↦ (1 : ℝ)) := by
      funext i; cases i <;> norm_num [d]
    rw [hd, Matrix.diagonal_one]
  have hskew (x : L) : (B x)ᵀ = -(B x) := by
    have hx := x.property
    have hx' : x.valᵀ * D = D * (-x.val) := by
      simpa only [L, so', mem_skewAdjointMatricesLieSubalgebra,
        mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint,
        Matrix.IsAdjointPair] using hx
    change (D * x.val)ᵀ = -(D * x.val); rw [Matrix.transpose_mul, hDTranspose, hx', mul_neg]
  have hdiag (x : L) (j : I) : B x j j = 0 := by
    have h := congrArg (fun A : Matrix I I ℝ ↦ A j j) (hskew x)
    change B x j j = -B x j j at h; linarith
  have hrefl (x : L) (i j : I) : B x j i = -B x i j :=
    congrArg (fun A : Matrix I I ℝ ↦ A i j) (hskew x)
  let pick (i j : Fin 3) : L →ₗ[ℝ] ℝ :=
    (LinearMap.proj (e.symm j)).comp ((LinearMap.proj (e.symm i)).comp B)
  let T : L →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi ![pick 0 1, pick 0 2, pick 1 2]
  have hT : Function.Injective T := by
    intro x y h; have h01 : B x (e.symm 0) (e.symm 1) = B y (e.symm 0) (e.symm 1) := congrFun h 0
    have h02 : B x (e.symm 0) (e.symm 2) = B y (e.symm 0) (e.symm 2) := congrFun h 1
    have h12 : B x (e.symm 1) (e.symm 2) = B y (e.symm 1) (e.symm 2) := congrFun h 2
    have hxy : B x = B y := by
      apply Matrix.ext; intro i j; obtain ⟨i, rfl⟩ := e.symm.surjective i
      obtain ⟨j, rfl⟩ := e.symm.surjective j
      fin_cases i <;> fin_cases j <;> grind
    apply Subtype.ext
    have hx : D * (B x) = x.val := by change D * (D * x.val) = _; rw [← mul_assoc, hD, one_mul]
    have hy : D * (B y) = y.val := by change D * (D * y.val) = _; rw [← mul_assoc, hD, one_mul]
    rw [← hx, ← hy, hxy]
  let eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ L := typeBEquivSo' (Fin 1) ℝ
  rw [eB.toLinearEquiv.finrank_eq]; simpa using LinearMap.finrank_le_finrank_of_injective hT
end Langlands.RealCoveringGroups

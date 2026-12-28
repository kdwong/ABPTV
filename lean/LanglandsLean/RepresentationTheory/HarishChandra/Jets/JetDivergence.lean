import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetDiagonal
import Mathlib.LinearAlgebra.Trace

/-! # Contraction and trace of an infinitesimal change of variables -/

noncomputable section

open Module LieAlgebra

namespace Langlands.HarishChandra.Jet

variable {ι L U : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup U] [Module ℂ U] (d : Basis ι ℂ L) (S : L →ₗ[ℂ] End ℂ U)

/-- Contraction against the coordinates of a vector.

Blueprint: harish_chandra.jet_divergence
-/
theorem contract_coordinates (Y : L) (u : U) :
    ∑ i, S (d i) ((d.coord i Y) • u) = S Y u := by
  simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Basis.coord_apply]
    using congrArg (fun Z ↦ S Z u) (d.sum_repr Y)

/-- A linear change on the dual factor moves to the primal factor.

Blueprint: harish_chandra.jet_divergence
-/
theorem contract_transpose (y : End ℂ L) (b : Dual ℂ L →ₗ[ℂ] U) :
    ∑ i, S (d i) (b ((d.coord i).comp y)) = ∑ i, S (y (d i)) (b (d.coord i)) := by
  have he (i : ι) : (d.coord i).comp y = ∑ j, (d.coord i (y (d j))) • d.coord j := by
    refine d.ext fun k ↦ ?_
    simp only [LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      smul_eq_mul,mul_comm (d.coord i (y (d _)))]
    simpa only [map_sum,map_smul,smul_eq_mul,Basis.coord_apply] using
      (congrArg (fun u ↦ d.coord i (y u)) (d.sum_repr (d k))).symm
  simp only [he,map_sum,map_smul b]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ contract_coordinates d S _ _

/-- The diagonal sum of the matrix of an endomorphism.

Blueprint: harish_chandra.jet_divergence
-/
theorem contract_trace (y : End ℂ L) :
    ∑ i, d.coord i (y (d i)) = LinearMap.trace ℂ L y := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ d,Matrix.trace]
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,Basis.coord_apply]

/-- The adjoint contribution to the divergence vanishes for a unimodular algebra.

Blueprint: harish_chandra.jet_divergence
-/
theorem contract_ad (hu : ∀ X, LinearMap.trace ℂ L (ad ℂ L X) = 0)
    (b : Dual ℂ L →ₗ[ℂ] U) : ∑ i, b ((d.coord i).comp (ad ℂ L (d i))) = 0 := by
  rw [← map_sum]
  have he : ∑ i, (d.coord i).comp (ad ℂ L (d i)) = 0 := by
    refine LinearMap.ext fun X ↦ ?_
    simp only [LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.zero_apply,ad_apply]
    have ht := contract_trace d (ad ℂ L X)
    rw [hu] at ht
    simp only [ad_apply] at ht
    simp only [show ∀ i, ⁅d i,X⁆ = -⁅X,d i⁆ from fun i ↦ (lie_skew _ _).symm,
      map_neg,Finset.sum_neg_distrib,ht,neg_zero]
  rw [he,map_zero]

end Langlands.HarishChandra.Jet

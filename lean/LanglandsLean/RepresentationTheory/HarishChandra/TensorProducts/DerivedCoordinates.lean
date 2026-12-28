import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedKilling
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.CovariantMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Adjoint coordinates with simultaneous Lie and compact covariance -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] (P : HarishChandraPair K g)

set_option maxHeartbeats 1800000 in
/-- The adjoint matrix with entries represented in the derived ideal.

Blueprint: harish_chandra.derived_coordinates
-/
theorem derived_coordinates [HasCentralRadical ℂ g] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : Basis ι ℂ g) :
    ∃ A : Matrix ι ι g, IsCovariant P A ∧ (∀ j k, A j k ∈ derivedSeries ℂ g 1) ∧
      ∀ X j l, killingForm ℂ g X (A j l) = LinearMap.toMatrix e e (ad ℂ g X) j l := by
  have := P.finite
  let M := (derivedSeries ℂ g 1).toSubmodule
  let u := LinearMap.toMatrix e e
  choose a hn h using fun j l ↦ derived_functional ((Matrix.entryLinearMap ℂ ℂ j l).comp u.toLinearMap)
  let A := Matrix.of a
  have ha (j l) : A j l ∈ M := hn j l
  have he (X j l) : killingForm ℂ g X (A j l) = u (ad ℂ g X) j l := (h j l X).symm
  refine ⟨A,⟨fun k ↦ ?_,fun X ↦ ?_⟩,ha,he⟩
  · refine ⟨u (P.adjoint k⁻¹),u (P.adjoint k),?_,?_,fun j l ↦ ?_⟩
    · rw [← LinearMap.toMatrix_mul,← map_mul,inv_mul_cancel,map_one,LinearMap.toMatrix_one]
    · rw [← LinearMap.toMatrix_mul,← map_mul,mul_inv_cancel,map_one,LinearMap.toMatrix_one]
    rw [← sub_eq_zero]
    refine derived_separation _ (M.sub_mem (derived_compact P k _ (ha _ _)) (M.sum_mem fun p _ ↦
      M.sum_mem fun q _ ↦ M.smul_mem _ (ha p q))) fun X ↦ ?_
    rw [map_sub,killing_transport,he,adjoint_conjugate,inv_inv]
    simp only [u,LinearMap.toMatrix_mul,Matrix.mul_assoc]
    simp only [Matrix.mul_apply,map_sum,map_smul,he,u,smul_eq_mul,Finset.mul_sum]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  refine ⟨u (ad ℂ g X),fun j k ↦ ?_⟩
  rw [← sub_eq_zero]
  have hx : ⁅X,A j k⁆ ∈ M := (derivedSeries ℂ g 1).lie_mem (ha j k)
  refine derived_separation _ (M.sub_mem hx (M.sum_mem fun l _ ↦ M.sub_mem
    (M.smul_mem _ (ha j l)) (M.smul_mem _ (ha l k)))) fun Y ↦ ?_
  rw [map_sub,← LieModule.traceForm_apply_lie_apply ℂ g g Y X (A j k),he,
    LieHom.map_lie,LieRing.of_associative_ring_bracket,map_sub]
  simp only [u,LinearMap.toMatrix_mul,Matrix.sub_apply,Matrix.mul_apply,map_sum,
    map_sub,map_smul,he,smul_eq_mul,Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

end Langlands.HarishChandra.Osborne

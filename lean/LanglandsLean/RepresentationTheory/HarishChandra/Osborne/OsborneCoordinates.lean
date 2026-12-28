import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.KillingCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneKilling
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # A covariant matrix representing all adjoint coordinates -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] (P : HarishChandraPair K g)

set_option maxHeartbeats 1450000 in
/-- Adjoint matrix coefficients have Killing representatives whose
compact transformation is conjugation by scalar matrices.

Blueprint: harish_chandra.osborne_coordinates
-/
theorem adjoint_coordinates [HasCentralRadical ℂ g] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : Basis ι ℂ g) :
    ∃ A : Matrix ι ι g,
      (∀ X j l, killingForm ℂ g X (A j l) = LinearMap.toMatrix e e (ad ℂ g X) j l) ∧
      ∀ k j l, P.adjoint k (A j l) =
        ∑ p, ∑ q, (LinearMap.toMatrix e e (P.adjoint k⁻¹) j p *
          LinearMap.toMatrix e e (P.adjoint k) q l) • A p q := by
  obtain ⟨M,hm,hz,hf⟩ := killing_complement P
  let u := LinearMap.toMatrix e e
  choose a hn h using fun j l ↦ hf ((Matrix.entryLinearMap ℂ ℂ j l).comp u.toLinearMap)
  let A := Matrix.of a
  have ha (j l) : A j l ∈ M := hn j l
  have he (X j l) : killingForm ℂ g X (A j l) = u (ad ℂ g X) j l := (h j l X).symm
  refine ⟨A,he,fun k j l ↦ ?_⟩
  rw [← sub_eq_zero]
  refine hz _ (M.sub_mem (hm k (ha _ _)) (M.sum_mem fun p _ ↦
    M.sum_mem fun q _ ↦ M.smul_mem _ (ha p q))) fun X ↦ ?_
  rw [map_sub,killing_transport,he,adjoint_conjugate,inv_inv]
  simp only [u,LinearMap.toMatrix_mul,Matrix.mul_assoc]
  simp only [Matrix.mul_apply,map_sum,map_smul,he,u,smul_eq_mul,Finset.mul_sum]
  rw [sub_eq_zero]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

end Langlands.HarishChandra.Osborne

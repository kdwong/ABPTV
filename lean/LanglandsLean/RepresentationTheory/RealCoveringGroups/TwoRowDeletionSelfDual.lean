import LanglandsLean.RepresentationTheory.RealCoveringGroups.TwoRowPolytabloids
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Self-duality of the two-row deletion representation

Home node: unitary_shimura.two_row_deletion_self_dual.
-/

noncomputable section

open Module Set
open scoped BigOperators

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "P[" j "]" => (powersetCard ι j → ℂ)
set_option quotPrecheck false in
local notation "U[" k "]" => (twoRowDeletionKernel (ι := ι) k).toSubmodule
set_option quotPrecheck false in
local notation "ρ[" k "]" => (twoRowDeletionKernel (ι := ι) k).toRepresentation

private theorem subsetDeletion_conj_mem_ker (k : ℕ) (x : U[k]) :
    (fun S ↦ (starRingEnd ℂ) (x.val S)) ∈ U[k] := by
  have hx := x.property
  change subsetDeletion k x.val = 0 at hx
  change subsetDeletion k (fun S ↦ (starRingEnd ℂ) (x.val S)) = 0
  funext T
  have h := congrFun hx T
  change (∑ S : powersetCard ι (k + 1), if T.val ⊆ S.val then x.val S else 0) = 0 at h
  change (∑ S : powersetCard ι (k + 1), if T.val ⊆ S.val then (starRingEnd ℂ) (x.val S) else 0) = 0
  simpa only [map_sum, apply_ite, map_zero] using congrArg (starRingEnd ℂ) h

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The coordinate bilinear form identifies the two-row deletion
representation with its contragredient.

Blueprint: unitary_shimura.two_row_deletion_self_dual
-/
def twoRowDeletionKernelSelfDual (k : ℕ) :
    Representation.Equiv ρ[k] (ρ[k]).dual := by
  let B : P[k+1] →ₗ[ℂ] Module.Dual ℂ P[k+1] := dotProductBilin (R := ℂ) (S := ℂ)
  let Q : U[k] →ₗ[ℂ] Module.Dual ℂ U[k] :=
    (((U[k]).subtype.dualMap).comp B).comp (U[k]).subtype
  have hQinj : Function.Injective Q := by
    apply (injective_iff_map_eq_zero Q).mpr
    intro x hx
    let y : U[k] := ⟨_, subsetDeletion_conj_mem_ker k x⟩
    have h := LinearMap.congr_fun hx y
    change (∑ S : powersetCard ι (k + 1), x.val S * (starRingEnd ℂ) (x.val S)) = 0 at h
    simp_rw [Complex.mul_conj] at h
    have hre : ∑ S : powersetCard ι (k + 1), Complex.normSq (x.val S) = 0 := by
      simpa only [map_sum, Complex.coe_reAddGroupHom,
        Complex.ofReal_re, Complex.zero_re] using congrArg Complex.reAddGroupHom h
    apply Subtype.ext
    funext S
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun T _ ↦ Complex.normSq_nonneg (x.val T))).mp hre
        S (Finset.mem_univ _))
  let E := Q.linearEquivOfInjective hQinj Subspace.dual_finrank_eq.symm
  refine Representation.Equiv.mk E ?_
  intro σ
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  let s := subsetPermutation (k + 1) σ
  change (∑ S, x.val (s.symm S) * y.val S) = ∑ S, x.val S * y.val (s S)
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.sum_comp s (fun S ↦ x.val (s.symm S) * y.val S)).symm

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialLinearCofactorChart
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADiagonalRootCoordinates
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The tangent space of the real diagonal Cartan -/

noncomputable section

open Matrix LieAlgebra
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialLinearCofactor

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "L" => SpecialLinear.sl J ℝ
local notation "S" => specialLinearCofactorSpace
local notation "Iₗ" j => 𝓘(ℝ, ↥(S j))
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "𝔤" j => GroupLieAlgebra (Iₗ j) SL

local instance typeACartanCurveRegularity (j : J) : LieGroup (Iₗ j) (minSmoothness ℝ 3) SL :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The transported diagonal Cartan consists of the velocities of smooth
curves in the determinant-one diagonal subgroup through the identity.

Blueprint: unitary_shimura.type_a_diagonal_lie_cartan
-/
theorem typeADiagonalCartanIn_mem_iff_diagonalCurve (j : J) (D : (𝔤 j) ≃ₗ⁅ℝ⁆ L)
    (hD : ∀ X : 𝔤 j, (D X : M) =
      ((show S j from X) : M) - ((show S j from X) : M).trace • Matrix.single j j 1)
    (X : 𝔤 j) :
    X ∈ typeADiagonalCartanIn D ↔
      ∃ g : ℝ → SL, ContMDiff 𝓘(ℝ, ℝ) (Iₗ j) ∞ g ∧ g 0 = 1 ∧
        (∀ t, g t ∈ specialLinearDiagonalCartan J) ∧
        mfderiv 𝓘(ℝ, ℝ) (Iₗ j) g 0 (1 : ℝ) = X := by
  have hentry (g : ℝ → SL) (hg : ContMDiff 𝓘(ℝ, ℝ) (Iₗ j) ∞ g)
      (h0 : g 0 = 1) (a b : J) :
      deriv (fun t ↦ (g t).val a b) 0 =
        (D (mfderiv 𝓘(ℝ, ℝ) (Iₗ j) g 0 (1 : ℝ)) : M) a b := by
    let A : M →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap
    have hA : ContMDiff Iₘ 𝓘(ℝ, ℝ) ∞ A := A.contDiff.contMDiff
    let V : 𝔤 j := mfderiv 𝓘(ℝ, ℝ) (Iₗ j) g 0 (1 : ℝ)
    have hM := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := Iₗ j) (I'' := Iₘ)
      (x := (0 : ℝ)) (g := fun y : SL ↦ y.val)
      ((contMDiff_specialLinearCofactor_val j).mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp)) h0 (1 : ℝ)
    have hMt : mfderiv 𝓘(ℝ, ℝ) Iₘ (fun t ↦ (g t).val) 0 (1 : ℝ) = (D V : M) :=
      hM.trans ((mfderiv_specialLinearCofactor_val_one_apply j (show S j from V)).trans (hD V).symm)
    have hC := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := Iₘ) (I'' := 𝓘(ℝ, ℝ))
      (0 : ℝ) (hA.mdifferentiableAt (by simp))
      (((contMDiff_specialLinearCofactor_val j).comp hg).mdifferentiableAt (by simp)) (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t ↦ (g t).val a b) 0 (1 : ℝ) =
      mfderiv Iₘ 𝓘(ℝ, ℝ) A ((g 0).val)
        (mfderiv 𝓘(ℝ, ℝ) Iₘ (fun t ↦ (g t).val) 0 (1 : ℝ)) at hC
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, hMt] at hC
    change (fderiv ℝ (fun t ↦ (g t).val a b) 0) (1 : ℝ) = A (D V : M) at hC
    change (fderiv ℝ (fun t ↦ (g t).val a b) 0) (1 : ℝ) = A (D V : M)
    exact hC
  constructor
  · intro hX
    have hd : (D X : M).IsDiag := hX
    let d : J → ℝ := fun a ↦ (D X : M) a a
    have ht : ∑ a : J, d a = 0 := (D X).property
    let g (t : ℝ) : SL := ⟨Matrix.diagonal (fun a ↦ Real.exp (t * d a)), by
      rw [Matrix.det_diagonal, ← Real.exp_sum, ← Finset.mul_sum, ht, mul_zero, Real.exp_zero]⟩
    have h0 : g 0 = 1 := by
      apply Subtype.ext
      change Matrix.diagonal (fun a ↦ Real.exp (0 * d a)) = 1
      simp only [zero_mul, Real.exp_zero]
      exact Matrix.diagonal_one
    have hg : ContMDiff 𝓘(ℝ, ℝ) (Iₗ j) ∞ g := by
      apply contMDiff_into_specialLinearCofactor_of_entries j g
      intro a b
      change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun t ↦ Matrix.diagonal (fun c ↦ Real.exp (t * d c)) a b)
      by_cases hab : a = b
      · subst b
        simp only [Matrix.diagonal_apply_eq]
        have hf : ContDiff ℝ ∞ (fun t : ℝ ↦ t * d a) := contDiff_id.mul contDiff_const
        exact (Real.contDiff_exp.comp hf).contMDiff
      · simpa only [Matrix.diagonal_apply_ne _ hab] using
          (contMDiff_const (c := (0 : ℝ)) :
            ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun _ : ℝ ↦ (0 : ℝ)))
    refine ⟨g, hg, h0, fun t ↦ ⟨_, rfl⟩, ?_⟩
    apply D.injective
    apply Subtype.ext
    ext a b
    change (D (mfderiv 𝓘(ℝ, ℝ) (Iₗ j) g 0 (1 : ℝ)) : M) a b = (D X : M) a b
    rw [← hentry g hg h0 a b]
    change deriv (fun t ↦ Matrix.diagonal (fun c ↦ Real.exp (t * d c)) a b) 0 = _
    by_cases hab : a = b
    · subst b
      simp only [Matrix.diagonal_apply_eq]
      have h : HasDerivAt (fun t : ℝ ↦ t * d a) (1 * d a) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (d a)
      simpa only [zero_mul, Real.exp_zero, one_mul] using h.exp.deriv
    · rw [hd hab]
      simp only [Matrix.diagonal_apply_ne _ hab, deriv_const]
  · rintro ⟨g, hg, h0, hdiag, hX⟩
    change (D X : M).IsDiag
    intro a b hab
    rw [← hX, ← hentry g hg h0 a b]
    have hzero : (fun t ↦ (g t).val a b) = fun _ : ℝ ↦ 0 := by
      funext t
      obtain ⟨d, hd⟩ := hdiag t
      change (g t).val = Matrix.diagonal d at hd
      rw [hd, Matrix.diagonal_apply_ne _ hab]
    rw [hzero, deriv_const]

end Langlands.RealCoveringGroups


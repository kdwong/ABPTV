import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialLinearCofactorChart
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Geometry.Lie.InvariantVectorField.Basic

/-! # The inverse-transpose involution in the cofactor atlas -/

noncomputable section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialLinearCofactor
attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "S" => specialLinearCofactorSpace
local notation "Iₗ" j => 𝓘(ℝ, ↥(S j))
local notation "Iₘ" => 𝓘(ℝ, M)

private theorem sl_transpose_inv (g : SL) : (g⁻¹).transpose = g.transpose⁻¹ := by
  apply Subtype.ext
  exact Matrix.adjugate_transpose g.val

private theorem sl_inverse_transpose_involutive (g : SL) :
    (((g⁻¹).transpose)⁻¹).transpose = g := by
  rw [← sl_transpose_inv g⁻¹, inv_inv]
  apply Subtype.ext
  exact Matrix.transpose_transpose g.val

/-- The inverse-transpose automorphism of the real special linear group.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
def typeAInverseTranspose : MulAut SL where
  toFun g := (g⁻¹).transpose
  invFun g := (g⁻¹).transpose
  left_inv := sl_inverse_transpose_involutive
  right_inv := sl_inverse_transpose_involutive
  map_mul' g h := by
    rw [_root_.mul_inv_rev]
    apply Subtype.ext
    exact Matrix.transpose_mul _ _

/-- A determinant-one matrix is fixed by inverse transpose exactly when it is orthogonal.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
theorem typeAInverseTranspose_fixed_iff (g : SL) :
    typeAInverseTranspose g = g ↔ g.val ∈ Matrix.specialOrthogonalGroup J ℝ := by
  have hleft : (g⁻¹).val * g.val = (1 : M) :=
    congrArg (fun a : SL ↦ a.val) (inv_mul_cancel g)
  have hright : g.val * (g⁻¹).val = (1 : M) :=
    congrArg (fun a : SL ↦ a.val) (mul_inv_cancel g)
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  constructor
  · intro h
    have ht : ((g⁻¹).val : M)ᵀ = g.val := congrArg (fun a : SL ↦ a.val) h
    have he : (g⁻¹).val = g.valᵀ := by
      simpa only [Matrix.transpose_transpose] using congrArg Matrix.transpose ht
    exact ⟨he ▸ hleft, g.property⟩
  · rintro ⟨h, _⟩
    have he : g.valᵀ = (g⁻¹).val := by
      calc
        g.valᵀ = g.valᵀ * (g.val * (g⁻¹).val) := by rw [hright, mul_one]
        _ = (g.valᵀ * g.val) * (g⁻¹).val := (mul_assoc _ _ _).symm
        _ = (g⁻¹).val := by rw [h, one_mul]
    apply Subtype.ext
    change ((g⁻¹).val : M)ᵀ = g.val
    rw [← he, Matrix.transpose_transpose]

/-- The inverse-transpose automorphism is smooth in the cofactor atlas.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
theorem contMDiff_typeAInverseTranspose (j : J) :
    ContMDiff (Iₗ j) (Iₗ j) ∞ (typeAInverseTranspose (J := J)) := by
  apply contMDiff_into_specialLinearCofactor_of_entries j
  intro a b
  exact (contMDiff_specialLinearCofactor_entry j b a).comp (contMDiff_inv (Iₗ j) ∞)

/-- The inverse of the inverse-transpose automorphism is smooth.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
theorem contMDiff_typeAInverseTranspose_symm (j : J) :
    ContMDiff (Iₗ j) (Iₗ j) ∞ (typeAInverseTranspose (J := J)).symm :=
  contMDiff_typeAInverseTranspose j

local instance typeACofactorInvolutionRegularity (j : J) : LieGroup (Iₗ j) (minSmoothness ℝ 3) SL :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

local instance typeACofactorInvolutionMatrixChartedSpace : ChartedSpace M M := chartedSpaceSelf M

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The differential of inverse transpose is negative transpose in matrix coordinates.

Blueprint: unitary_shimura.special_linear_cofactor_chart
-/
theorem typeACofactorInverseTranspose_mfderiv_matrix (j : J)
    (D : GroupLieAlgebra (Iₗ j) SL ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl J ℝ)
    (hD : ∀ X : GroupLieAlgebra (Iₗ j) SL,
      (D X : M) = ((show S j from X) : M) - ((show S j from X) : M).trace • Matrix.single j j 1)
    (X : GroupLieAlgebra (Iₗ j) SL) :
    (D (mfderiv (Iₗ j) (Iₗ j) (typeAInverseTranspose (J := J)) 1 X) : M) = -(D X : M)ᵀ := by
  let m : SL → M := fun g ↦ g.val
  let T : M →L[ℝ] M := (Matrix.transposeLinearEquiv J J ℝ ℝ).toLinearMap.toContinuousLinearMap
  let v : SL → SL := Inv.inv
  let θ : MulAut SL := typeAInverseTranspose
  have hm : ContMDiff (Iₗ j) Iₘ ∞ m := contMDiff_specialLinearCofactor_val j
  have hT : ContMDiff Iₘ Iₘ ∞ T := T.contDiff.contMDiff
  have hv : ContMDiff (Iₗ j) (Iₗ j) ∞ v := contMDiff_inv (Iₗ j) ∞
  have hθ : ContMDiff (Iₗ j) (Iₗ j) ∞ θ := contMDiff_typeAInverseTranspose j
  have hd (Y : GroupLieAlgebra (Iₗ j) SL) :
      mfderiv (Iₗ j) Iₘ m 1 Y = (D Y : M) :=
    (mfderiv_specialLinearCofactor_val_one_apply j (show S j from Y)).trans (hD Y).symm
  have h₁ := mfderiv_comp_apply_of_eq (I := Iₗ j) (I' := Iₗ j) (I'' := Iₘ)
    (x := (1 : SL)) (f := θ) (g := m) (hm.mdifferentiableAt (by simp))
    (hθ.mdifferentiableAt (by simp)) θ.map_one X
  have h₂ := mfderiv_comp_apply_of_eq (I := Iₗ j) (I' := Iₗ j) (I'' := Iₘ)
    (x := (1 : SL)) (f := v) (g := m) (hm.mdifferentiableAt (by simp))
    (hv.mdifferentiableAt (by simp)) (inv_one : v 1 = 1) X
  have hn : (mfderiv (Iₗ j) (Iₗ j) v 1 X : S j) = -X :=
    GroupLieAlgebra.mfderiv_inv_one_apply (I := Iₗ j) X
  have h₂' : mfderiv (Iₗ j) Iₘ (m ∘ v) 1 X = -(D X : M) :=
    h₂.trans ((congrArg (fun Y : S j ↦ mfderiv (Iₗ j) Iₘ m 1 Y) hn).trans
      ((hd (-X)).trans (by rw [map_neg]; rfl)))
  have h₃ := mfderiv_comp_apply (I := Iₗ j) (I' := Iₘ) (I'' := Iₘ)
    (x := (1 : SL)) (f := m ∘ v) (g := T) (hT.mdifferentiableAt (by simp))
    ((hm.comp hv).mdifferentiableAt (by simp)) X
  change mfderiv (Iₗ j) Iₘ (m ∘ θ) 1 X =
      mfderiv Iₘ Iₘ T ((m ∘ v) 1) (mfderiv (Iₗ j) Iₘ (m ∘ v) 1 X) at h₃
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h₃
  calc
    (D (mfderiv (Iₗ j) (Iₗ j) θ 1 X) : M) =
        mfderiv (Iₗ j) Iₘ (m ∘ θ) 1 X := (hd _).symm.trans h₁.symm
    _ = T (-(D X : M)) := h₃.trans (congrArg T h₂')
    _ = -(D X : M)ᵀ := by
      change (-(D X : M))ᵀ = _
      rw [Matrix.transpose_neg]

end Langlands.RealCoveringGroups

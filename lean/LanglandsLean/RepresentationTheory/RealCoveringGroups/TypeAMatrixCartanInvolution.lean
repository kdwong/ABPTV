import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixDiagonalCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAUpperTriangularLogDifferential

/-! # Negative transpose and the original triangular logarithm in type A -/

noncomputable section

open Matrix LieAlgebra
open scoped ContDiff Manifold Matrix.Norms.Operator LieGroup

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

variable {J V : Type*} [Fintype J] [DecidableEq J] [LieRing V] [LieAlgebra ℝ V]

local notation "M" => Matrix J J ℝ
local notation "a[" D "]" => ((typeAMatrixDiagonalCartan J).comap (D).toLieHom)

/-- Negative transpose is a Lie automorphism of the full matrix algebra.

Blueprint: unitary_shimura.type_a_matrix_cartan_involution
-/
def typeAMatrixNegativeTranspose (J : Type*) [Fintype J] [DecidableEq J] :
    Matrix J J ℝ ≃ₗ⁅ℝ⁆ Matrix J J ℝ where
  toFun X := -Xᵀ
  invFun X := -Xᵀ
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' X Y := by simp only [Matrix.transpose_add, neg_add]
  map_smul' c X := by simp only [Matrix.transpose_smul, smul_neg, RingHom.id_apply]
  map_lie' {X Y} := by
    change -(X * Y - Y * X)ᵀ = (-Xᵀ) * (-Yᵀ) - (-Yᵀ) * (-Xᵀ)
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, neg_sub, neg_mul_neg]

/-- The negative-transpose automorphism on the represented Lie algebra.

Blueprint: unitary_shimura.type_a_matrix_cartan_involution
-/
def typeAMatrixCartanInvolution (D : V ≃ₗ⁅ℝ⁆ M) : V ≃ₗ⁅ℝ⁆ V :=
  (D.trans (typeAMatrixNegativeTranspose J)).trans D.symm

private theorem typeAMatrixCartanInvolution_matrix (D : V ≃ₗ⁅ℝ⁆ M) (X : V) :
    D (typeAMatrixCartanInvolution D X) = -(D X)ᵀ :=
  D.apply_symm_apply _

/-- The transported negative transpose is involutive.

Blueprint: unitary_shimura.type_a_matrix_cartan_involution
-/
theorem typeAMatrixCartanInvolution_involutive (D : V ≃ₗ⁅ℝ⁆ M) :
    Function.Involutive (typeAMatrixCartanInvolution D) := by
  intro X
  apply D.injective
  change D (typeAMatrixCartanInvolution D (typeAMatrixCartanInvolution D X)) = D X
  rw [typeAMatrixCartanInvolution_matrix, typeAMatrixCartanInvolution_matrix]
  simp

/-- On the transported diagonal Cartan the involution is minus the identity.

Blueprint: unitary_shimura.type_a_matrix_cartan_involution
-/
theorem typeAMatrixCartanInvolution_diagonal (D : V ≃ₗ⁅ℝ⁆ M) (H : a[D]) :
    typeAMatrixCartanInvolution D H.val = -H.val := by
  have hd : (D H.val).IsDiag := H.property
  have ht : (D H.val)ᵀ = D H.val := by
    rw [← hd.diagonal_diag, Matrix.diagonal_transpose]
  apply D.injective
  change D (typeAMatrixCartanInvolution D H.val) = D (-H.val)
  rw [typeAMatrixCartanInvolution_matrix, ht, map_neg]

set_option backward.isDefEq.respectTransparency false in
/-- The original matrix diagonal coordinate map on the transported Cartan.

Blueprint: unitary_shimura.type_a_matrix_cartan_involution
-/
def typeAMatrixDiagonalCoordinates_comap (D : V ≃ₗ⁅ℝ⁆ M) : a[D] ≃ₗ[ℝ] (J → ℝ) := by
  have h : (a[D]).map D.toLieHom = typeAMatrixDiagonalCartan J := by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact hY
    · intro hX
      refine ⟨D.symm X, ?_, D.apply_symm_apply X⟩
      change D (D.symm X) ∈ typeAMatrixDiagonalCartan J
      rwa [D.apply_symm_apply]
  exact (D.ofSubalgebras _ _ h).toLinearEquiv.trans typeAMatrixDiagonalCoordinates

theorem typeAMatrixDiagonalCoordinates_comap_apply (D : V ≃ₗ⁅ℝ⁆ M) (H : a[D]) (i : J) :
    typeAMatrixDiagonalCoordinates_comap D H i = D H.val i i :=
  rfl

section Original

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "G" => Matrix.GeneralLinearGroup J ℝ
local notation "B" => typeAUpperTriangularSubgroup J
local notation "Iₘ" => 𝓘(ℝ, Matrix J J ℝ)
local notation "Iᵦ" => 𝓘(ℝ, ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (id : J → J)))
local notation "a₀[" D "]" => ((typeAMatrixDiagonalCartan J).comap (D).toLieHom)

set_option backward.isDefEq.respectTransparency false in
/-- On vectors whose inclusion differential lies in the Cartan, the
original triangular logarithm differentiates to its diagonal coordinate map.

Blueprint: unitary_shimura.type_a_matrix_cartan_involution
-/
theorem mfderiv_typeAUpperTriangularLog_cartan :
    let := typeAUpperTriangularChartedSpace (J := J)
    let D : GroupLieAlgebra Iₘ G ≃ₗ⁅ℝ⁆ Matrix J J ℝ := LieGroups.unitsLieAlgebraEquiv
    ∀ (Y : TangentSpace Iᵦ (1 : B))
      (hY : mfderiv Iᵦ Iₘ ((B).subtype : B → G) 1 Y ∈ a₀[D]),
      mfderiv Iᵦ 𝓘(ℝ, J → ℝ) (fun b : B ↦ (typeAUpperTriangularLog b).toAdd) 1 Y =
        typeAMatrixDiagonalCoordinates_comap D ⟨_, hY⟩ := by
  intro atlas D Y hY
  let := atlas
  funext i
  rw [typeAMatrixDiagonalCoordinates_comap_apply]
  exact mfderiv_typeAUpperTriangularLog_apply Y i

end Original

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitDiagonal

/-! # The original Cartan in paired even orthogonal coordinates -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieAlgebra.Orthogonal LieModule Matrix
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure
attribute [local instance] isCartanSubalgebra_typeDDiagonalCartan
  isTriangularizable_typeDDiagonalCartan LieRing.ofAssociativeRing

section PairedMatrix

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix (J ⊕ J) (J ⊕ J) ℝ
local notation "P" => PD J ℝ

private theorem typeDEquivSo'_matrix (X : typeD J ℝ) :
    (typeDEquivSo' J ℝ X : M) = P⁻¹ * (X : M) * P := by
  unfold typeDEquivSo'
  unfold typeD at X ⊢
  rw [LieEquiv.trans_apply, LieEquiv.ofEq_apply, skewAdjointMatricesLieSubalgebraEquiv_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal even orthogonal Cartan becomes off-diagonal
in the paired signature coordinates.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem typeDEquivSo'_diagonalCartan (x : J → ℝ) :
    (typeDEquivSo' J ℝ (typeDDiagonalLinearEquiv x : typeD J ℝ) : M) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal (Function.Embedding.refl J) (-x))
        (orthogonalProductSplitDiagonal (Function.Embedding.refl J) (-x))ᵀ 0 := by
  let D := Matrix.diagonal x
  let X : M := Matrix.diagonal (typeDDiagonalCoordinate x)
  let Y : M := Matrix.fromBlocks 0 (-D) (-D) 0
  have hX : X = Matrix.fromBlocks D 0 0 (-D) := by
    ext (i | i) (j | j) <;>
      simp [X, D, typeDDiagonalCoordinate, Matrix.diagonal_apply]
  have hXY : X * P = P * Y := by
    rw [hX]
    simp [PD, Y, Matrix.fromBlocks_multiply]
  have hY : P⁻¹ * X * P = Y := by
    rw [Matrix.mul_assoc, hXY, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  rw [typeDEquivSo'_matrix]
  change P⁻¹ * X * P = _
  rw [hY]
  ext (i | i) (j | j) <;>
    simp [Y, D, Matrix.transpose_apply, orthogonalProductSplitDiagonal, Matrix.diagonal_apply] <;>
    by_cases h : i = j <;> simp [h, eq_comm]

/-- Negative transpose is the Cartan involution in the paired signature coordinates. -/
theorem typeDEquivSo'_matrixInvolution (X : typeD J ℝ) :
    (typeDEquivSo' J ℝ (typeDMatrixInvolution X) : M) =
      -(typeDEquivSo' J ℝ X : M)ᵀ := by
  have hP : P⁻¹ = ⅟(2 : ℝ) • Pᵀ := Matrix.inv_eq_right_inv (pd_inv J ℝ)
  rw [typeDEquivSo'_matrix, typeDEquivSo'_matrix, typeDMatrixInvolution_matrix, hP,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_transpose]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul,
    smul_neg, Matrix.mul_assoc]

end PairedMatrix

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "IG" G:arg => 𝓘(ℝ, E G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local notation "𝔤" => GroupLieAlgebra (IG G) (Sℝ ⟶ G.X)

local instance originalTypeDPairedFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ (E G))

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The original split Cartan and its roots admit the same paired
coordinates in which the Cartan involution is negative transpose.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem exists_typeDPairedLieEquiv_matching_originalCartan
    [IsKilling ℝ 𝔤] (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (IG G) (IG G) ∞ θ) (hi : ContMDiff (IG G) (IG G) ∞ θ.symm)
    {r : ℕ} (e₀ : typeD (Fin r) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤)) :
    let J := Fin r
    let M := Matrix (J ⊕ J) (J ⊕ J) ℝ
    let a₀ : LieSubalgebra ℝ (typeD J ℝ) := typeDDiagonalCartan
    ∃ (d : 𝔤 ≃ₗ⁅ℝ⁆ so' J J ℝ) (x : a ≃ₗ[ℝ] (J → ℝ))
      (u : a.root ≃ a₀.root),
      (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) ∧
      (∀ H : a, (d (H : 𝔤) : M) =
        Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal (Function.Embedding.refl J) (x H))
          (orthogonalProductSplitDiagonal (Function.Embedding.refl J) (x H))ᵀ 0) ∧
      ∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeDDiagonalLinearEquiv (-(x H))) := by
  classical
  intro J M a₀
  obtain ⟨e, hθe, hmap⟩ :=
    exists_typeDLieEquiv_matching_originalCartan G ϑ hϑ θ hθ hc hs hi e₀ a ha
  let : IsKilling ℝ (typeD J ℝ) := isKilling_of_equiv e.symm
  let eₐ : a₀ ≃ₗ⁅ℝ⁆ a := e.ofSubalgebras a₀ a hmap
  let y : a ≃ₗ[ℝ] (J → ℝ) := eₐ.symm.toLinearEquiv.trans typeDDiagonalLinearEquiv.symm
  let x := y.trans (LinearEquiv.neg ℝ)
  let d := e.symm.trans (typeDEquivSo' J ℝ)
  obtain ⟨F, _, hroot, _⟩ := Langlands.RootData.exists_rootPairingEquiv_of_lieEquiv a₀ a e hmap
  refine ⟨d, x, F.indexEquiv.symm, ?_, ?_, ?_⟩
  · intro X
    have h : e.symm (mulAutDifferential θ hs hi X) = typeDMatrixInvolution (e.symm X) := by
      apply e.injective
      change e (e.symm (mulAutDifferential θ hs hi X)) = e (typeDMatrixInvolution (e.symm X))
      rw [e.apply_symm_apply, hθe, e.apply_symm_apply]
    change (typeDEquivSo' J ℝ (e.symm (mulAutDifferential θ hs hi X)) : M) =
      -(typeDEquivSo' J ℝ (e.symm X) : M)ᵀ
    rw [h, typeDEquivSo'_matrixInvolution]
  · intro H
    have h : (typeDDiagonalLinearEquiv (y H) : typeD J ℝ) = e.symm (H : 𝔤) :=
      congrArg Subtype.val (typeDDiagonalLinearEquiv.apply_symm_apply (eₐ.symm H))
    change (typeDEquivSo' J ℝ (e.symm (H : 𝔤)) : M) = _
    rw [← h, typeDEquivSo'_diagonalCartan]
    rfl
  · intro α H
    let β := F.indexEquiv.symm α
    have hy : typeDDiagonalLinearEquiv (-(x H)) = eₐ.symm H := by
      change typeDDiagonalLinearEquiv (-(- (y H))) = _
      rw [neg_neg]
      exact typeDDiagonalLinearEquiv.apply_symm_apply (eₐ.symm H)
    obtain ⟨v, hv, hvne⟩ := β.1.exists_ne_zero
    have he : e v ∈ rootSpace a (α.1 : a → ℝ) := by
      have hw := (hroot β v).mpr hv
      rwa [show F.indexEquiv β = α from F.indexEquiv.apply_symm_apply α] at hw
    have h₁ := IsKilling.lie_eq_smul_of_mem_rootSpace he H
    have h₂ := IsKilling.lie_eq_smul_of_mem_rootSpace hv (eₐ.symm H)
    have h₂' := congrArg e h₂
    change e ⁅e.symm (H : 𝔤), v⁆ = e (β.1 (eₐ.symm H) • v) at h₂'
    rw [e.map_lie, e.apply_symm_apply, map_smul] at h₂'
    change ⁅(H : 𝔤), e v⁆ = α.1 H • e v at h₁
    rw [hy]
    have hne : e v ≠ 0 := fun hz ↦ hvne (e.injective (hz.trans e.map_zero.symm))
    exact smul_left_injective ℝ hne (h₁.symm.trans h₂')

end Langlands.RealCoveringGroups

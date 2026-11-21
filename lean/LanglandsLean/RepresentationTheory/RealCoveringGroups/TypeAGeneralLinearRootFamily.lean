import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAConsecutivePairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGeneralLinearPlaneDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixDiagonalRootSpaces

/-! # The original rank-one root homomorphisms in type A -/

noncomputable section

open Matrix LieAlgebra LieModule
open scoped ContDiff Manifold Matrix.Norms.Operator LieGroup

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "M" => Matrix J J ℝ
local notation "G" => Matrix.GeneralLinearGroup J ℝ
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "𝔤" => GroupLieAlgebra Iₘ G
local notation "E" => (LieGroups.unitsLieAlgebraEquiv (A := M))
local notation "a" => ((typeAMatrixDiagonalCartan J).comap (E).toLieHom)
local notation "G₂" => RealCoveringGroup.RealSL 2
local notation "T₂" => LieAlgebra.SpecialLinear.sl (Fin 2) ℝ
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "H" => (GeneralLinearGroup.det.comp (K).subtype).ker
local notation "κ" => (H).subtype.comp (typeASpecialOrthogonalToDeterminantKernel (J := J))
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "Iₖ" => 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))
local notation "C" => Fin (Fintype.card J - 2)

local instance generalLinearDiagonalCartan : (a).IsCartanSubalgebra :=
  typeAMatrixDiagonalCartan_comap_isCartan (E)

private def planeZeroBlock (e : Fin 2 ⊕ C ≃ J) (X : Matrix (Fin 2) (Fin 2) ℝ) : M :=
  (Matrix.fromBlocks X 0 0 (0 : Matrix C C ℝ)).submatrix e.symm e.symm

private theorem planeZeroBlock_single (e : Fin 2 ⊕ C ≃ J) (i j : Fin 2) (c : ℝ) :
    planeZeroBlock e (Matrix.single i j c) = Matrix.single (e (.inl i)) (e (.inl j)) c := by
  ext p q
  obtain ⟨p, rfl⟩ := e.surjective p
  obtain ⟨q, rfl⟩ := e.surjective q
  rcases p with p | p <;> rcases q with q | q <;>
    simp [planeZeroBlock, Matrix.submatrix_apply, Matrix.single_apply, e.injective.eq_iff]

omit [LinearOrder J] in
private theorem planeZeroBlock_sub (e : Fin 2 ⊕ C ≃ J) (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    planeZeroBlock e (X - Y) = planeZeroBlock e X - planeZeroBlock e Y := by
  ext p q
  obtain ⟨p, rfl⟩ := e.surjective p
  obtain ⟨q, rfl⟩ := e.surjective q
  rcases p with p | p <;> rcases q with q | q <;>
    simp [planeZeroBlock, Matrix.submatrix_apply, Matrix.sub_apply]

omit [LinearOrder J] in
private theorem planeZeroBlock_negativeTranspose (e : Fin 2 ⊕ C ≃ J) (Y : T₂) :
    planeZeroBlock e (sl2NegativeTranspose Y).val = -(planeZeroBlock e Y.val)ᵀ := by
  ext p q
  obtain ⟨p, rfl⟩ := e.surjective p
  obtain ⟨q, rfl⟩ := e.surjective q
  change planeZeroBlock e (-Y.valᵀ) (e p) (e q) = _
  rcases p with p | p <;> rcases q with q | q <;>
    simp [planeZeroBlock, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.neg_apply]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The original Lie, group, and compact rank-one maps associated with
a diagonal root are given by the same ordered coordinate plane.

Blueprint: unitary_shimura.type_a_general_linear_root_family
-/
theorem exists_typeAGeneralLinearRootData (o : J) :
    let := typeAOrthogonalChartedSpace o
    let _ : FiniteDimensional ℝ 𝔤 := FiniteDimensional.of_injective (E).toLinearMap (E).injective
    ∀ α : (a).root,
    ∃ (i j : J) (e : Fin 2 ⊕ C ≃ J) (φ : T₂ →ₗ⁅ℝ⁆ 𝔤),
      i ≠ j ∧ e (.inl 0) = i ∧ e (.inl 1) = j ∧
      (∀ X : a, α.1 X = (E) X.val i i - (E) X.val j j) ∧
      (E) (φ sl2E) = Matrix.single i j 1 ∧
      (E) (φ sl2H) = Matrix.single i i 1 - Matrix.single j j 1 ∧
      φ ≠ 0 ∧ φ sl2H ∈ a ∧ φ sl2E ∈ weightSpace 𝔤 (α.1 : a → ℝ) ∧
      (∀ Y : T₂, φ (sl2NegativeTranspose Y) = typeAMatrixCartanInvolution (E) (φ Y)) ∧
      ContMDiff I₂ Iₘ ∞ (typeAGeneralLinearPlaneInclusion e) ∧
      (∀ X : GroupLieAlgebra I₂ G₂,
        mfderiv I₂ Iₘ (typeAGeneralLinearPlaneInclusion e) 1 X = φ (sl2TangentLieEquiv X)) ∧
      IsNormalizedRootRotation (IG := Iₘ) (IK := Iₖ) (K).subtype
        φ (fun t ↦ κ (typeACompactPlaneRotation e t)) := by
  intro atlas dim α
  let := atlas
  let := dim
  obtain ⟨i, j, hij, hα⟩ := typeAMatrixDiagonal_root_coordinates (E) α
  obtain ⟨e, he₀, he₁⟩ := exists_typeA_planeIndexEquiv i j hij
  obtain ⟨φ, hf, hdf, hb, hrot⟩ := exists_typeAGeneralLinearPlaneDifferential o e
  have hE : (E) (φ sl2E) = Matrix.single i j 1 := by
    refine (hb sl2E).trans ?_
    change planeZeroBlock e (Matrix.single 0 1 1) = _
    rw [planeZeroBlock_single, he₀, he₁]
  have hH : (E) (φ sl2H) = Matrix.single i i 1 - Matrix.single j j 1 := by
    refine (hb sl2H).trans ?_
    change planeZeroBlock e (Matrix.single 0 0 1 - Matrix.single 1 1 1) = _
    rw [planeZeroBlock_sub, planeZeroBlock_single, planeZeroBlock_single, he₀, he₁]
  have hnon : φ ≠ 0 := by
    intro hz
    have h := congrArg (fun X : M ↦ X i j) hE
    simp [hz] at h
  have hcartan : φ sl2H ∈ a := by
    change ((E) (φ sl2H)).IsDiag
    rw [hH, ← Matrix.diagonal_single, ← Matrix.diagonal_single]
    exact (Matrix.isDiag_diagonal _).sub (Matrix.isDiag_diagonal _)
  have hw : φ sl2E ∈ weightSpace 𝔤 (α.1 : a → ℝ) := by
    apply (mem_weightSpace _ _).mpr
    intro X
    apply (E).injective
    change (E) ⁅X.val, φ sl2E⁆ = (E) (α.1 X • φ sl2E)
    rw [(E).map_lie, map_smul, hE]
    let Y : typeAMatrixDiagonalCartan J := ⟨(E) X.val, X.property⟩
    ext p q
    change ⁅Y.val, Matrix.single i j (1 : ℝ)⁆ p q = _
    rw [typeAMatrixDiagonal_bracket_entry Y, Matrix.smul_apply, smul_eq_mul, hα X]
    by_cases hpq : i = p ∧ j = q
    · obtain ⟨rfl, rfl⟩ := hpq
      rfl
    · simp [hpq]
  have hτ (Y : T₂) : φ (sl2NegativeTranspose Y) = typeAMatrixCartanInvolution (E) (φ Y) := by
    apply (E).injective
    change (E) (φ (sl2NegativeTranspose Y)) = (E) (typeAMatrixCartanInvolution (E) (φ Y))
    calc
      _ = planeZeroBlock e (sl2NegativeTranspose Y).val := hb _
      _ = -(planeZeroBlock e Y.val)ᵀ := planeZeroBlock_negativeTranspose e Y
      _ = _ := by
        have h : (E) (typeAMatrixCartanInvolution (E) (φ Y)) = -((E) (φ Y))ᵀ :=
          (E).apply_symm_apply _
        rw [h, hb Y]
        rfl
  exact ⟨i, j, e, φ, hij, he₀, he₁, hα, hE, hH, hnon, hcartan, hw, hτ, hf, hdf, hrot⟩

end Langlands.RealCoveringGroups

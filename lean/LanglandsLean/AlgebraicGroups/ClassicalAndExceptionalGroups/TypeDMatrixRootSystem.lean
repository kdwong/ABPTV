import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeDMatrixCartan
import LanglandsLean.AlgebraicGroups.RootData.StandardRootSets
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.Dual.Basis

/-! # Roots of the even hyperbolic diagonal Cartan -/

noncomputable section

open Matrix LieAlgebra LieAlgebra.Orthogonal LieModule Module
open Langlands.RootData
open scoped Matrix

namespace Langlands.ClassicalAndExceptionalGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "J" => ι ⊕ ι
local notation "Mat" => Matrix J J ℝ
local notation "𝔡" => typeD ι ℝ
local notation "a" => typeDDiagonalCartan (ι := ι)

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] isCartanSubalgebra_typeDDiagonalCartan
  isTriangularizable_typeDDiagonalCartan

/-- The positive hyperbolic coordinates identify the diagonal Cartan with the coordinate space. -/
def typeDDiagonalLinearEquiv : (ι → ℝ) ≃ₗ[ℝ] a where
  toFun h := ⟨⟨diagonal (signedDiagonalCoordinate h), typeD_diagonal_mem h⟩, isDiag_diagonal _⟩
  invFun H i := ((H : 𝔡) : Mat) (.inl i) (.inl i)
  left_inv h := funext fun i ↦ diagonal_apply_eq (signedDiagonalCoordinate h) (.inl i)
  right_inv H := Subtype.ext (Subtype.ext (typeD_diagonal_eq (H : 𝔡) H.property).symm)
  map_add' h k := by
    apply Subtype.ext
    apply Subtype.ext
    change diagonal (signedDiagonalCoordinate (h + k)) =
      diagonal (signedDiagonalCoordinate h) + diagonal (signedDiagonalCoordinate k)
    have he : signedDiagonalCoordinate (h + k) =
        fun i ↦ signedDiagonalCoordinate h i + signedDiagonalCoordinate k i := by
      funext i
      rcases i with i | i <;> simp [signedDiagonalCoordinate, add_comm]
    rw [he, diagonal_add]
  map_smul' c h := by
    apply Subtype.ext
    apply Subtype.ext
    change diagonal (signedDiagonalCoordinate (c • h)) = c • diagonal (signedDiagonalCoordinate h)
    rw [← diagonal_smul]
    congr 1
    funext i
    rcases i with i | i <;> simp [signedDiagonalCoordinate]

/-- The coordinate functionals on the diagonal Cartan. -/
def typeDDiagonalDualBasis : Basis ι ℝ (Dual ℝ a) :=
  ((Pi.basisFun ℝ ι).map typeDDiagonalLinearEquiv).dualBasis

theorem typeDDiagonalDualBasis_apply (i : ι) (H : a) :
    typeDDiagonalDualBasis i H = ((H : 𝔡) : Mat) (.inl i) (.inl i) := by
  rw [typeDDiagonalDualBasis, Basis.dualBasis_apply]
  change ((Pi.basisFun ℝ ι).repr (typeDDiagonalLinearEquiv.symm H)) i = _
  rw [Pi.basisFun_repr]
  rfl

private def typeDWeightCoordinate (e : Basis ι ℝ (Dual ℝ a)) : J → Dual ℝ a
  | .inl i => e i
  | .inr i => -e i

private theorem typeDWeightCoordinate_apply (p : J) (H : a) :
    typeDWeightCoordinate typeDDiagonalDualBasis p H =
      signedDiagonalCoordinate (typeDDiagonalLinearEquiv.symm H) p := by
  rcases p with i | i <;>
    simp [typeDWeightCoordinate, signedDiagonalCoordinate, typeDDiagonalDualBasis_apply,
      typeDDiagonalLinearEquiv]

private theorem typeD_rootSet_eq_differences (e : Basis ι ℝ (Dual ℝ a)) :
    rootSetD e = {w | ∃ i j : J, i ≠ j ∧ i ≠ typeDMatrixOpposite j ∧
      w = typeDWeightCoordinate e i - typeDWeightCoordinate e j} := by
  ext w
  constructor
  · rintro ⟨i, j, hij, ε, η, hε, hη, rfl⟩
    rcases hε with rfl | rfl <;> rcases hη with rfl | rfl
    · exact ⟨.inl i, .inr j, by simp [typeDMatrixOpposite, typeDWeightCoordinate, hij, sub_neg_eq_add]⟩
    · exact ⟨.inl i, .inl j, by simp [typeDMatrixOpposite, typeDWeightCoordinate, hij, sub_eq_add_neg]⟩
    · exact ⟨.inr i, .inr j, by simp [typeDMatrixOpposite, typeDWeightCoordinate, hij, sub_neg_eq_add]⟩
    · exact ⟨.inr i, .inl j, by simp [typeDMatrixOpposite, typeDWeightCoordinate, hij, sub_eq_add_neg]⟩
  · rintro ⟨i, j, hij, hop, rfl⟩
    rcases i with i | i <;> rcases j with j | j
    · have h : i ≠ j := fun h ↦ hij (by rw [h])
      exact ⟨i, j, h, 1, -1, Or.inl rfl, Or.inr rfl, by simp [typeDWeightCoordinate, sub_eq_add_neg]⟩
    · have h : i ≠ j := fun h ↦ hop (by rw [h]; rfl)
      exact ⟨i, j, h, 1, 1, Or.inl rfl, Or.inl rfl, by simp [typeDWeightCoordinate, sub_neg_eq_add]⟩
    · have h : i ≠ j := fun h ↦ hop (by rw [h]; rfl)
      exact ⟨i, j, h, -1, -1, Or.inr rfl, Or.inr rfl, by simp [typeDWeightCoordinate, sub_eq_add_neg]⟩
    · have h : i ≠ j := fun h ↦ hij (by rw [h])
      exact ⟨i, j, h, -1, 1, Or.inr rfl, Or.inl rfl, by simp [typeDWeightCoordinate, sub_eq_add_neg]⟩

variable [IsKilling ℝ (typeD ι ℝ)]

local instance typeDMatrixRootFinite : FiniteDimensional ℝ (typeD ι ℝ) := inferInstance

set_option maxHeartbeats 2500000 in
/-- The actual root set of the diagonal Cartan is the standard coordinate root set of type D.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem range_root_typeDDiagonalCartan :
    Set.range (IsKilling.rootSystem a).root = rootSetD typeDDiagonalDualBasis := by
  rw [typeD_rootSet_eq_differences]
  ext w
  constructor
  · rintro ⟨α, rfl⟩
    obtain ⟨X, hX, hX₀⟩ := α.val.exists_ne_zero
    have hentry : ∃ i j, (X : Mat) i j ≠ 0 := by
      by_contra! h
      apply hX₀
      apply Subtype.ext
      exact Matrix.ext h
    obtain ⟨i, j, hij₀⟩ := hentry
    have he : (IsKilling.rootSystem a).root α =
        typeDWeightCoordinate typeDDiagonalDualBasis i -
          typeDWeightCoordinate typeDDiagonalDualBasis j := by
      ext H
      have h := IsKilling.lie_eq_smul_of_mem_rootSpace hX H
      have h := congrArg (fun Y : 𝔡 ↦ (Y : Mat) i j) h
      change ⁅((H : 𝔡) : Mat), (X : Mat)⁆ i j = α.val H * (X : Mat) i j at h
      rw [typeD_diagonal_eq (H : 𝔡) H.property, Langlands.diagonal_lie_apply] at h
      simp only [IsKilling.rootSystem_root_apply, LinearMap.sub_apply, typeDWeightCoordinate_apply]
      exact (mul_right_cancel₀ hij₀ h).symm
    have hij : i ≠ j := by
      rintro rfl
      have hα : α.val.IsNonZero := by
        simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and] using α.property
      apply hα
      funext H
      change α.val H = 0
      simpa only [sub_self, LinearMap.zero_apply, IsKilling.rootSystem_root_apply,
        Weight.toLinear_apply]
        using LinearMap.congr_fun he H
    have hop : i ≠ typeDMatrixOpposite j := by
      rintro rfl
      have h := (mem_typeD_iff_opposite_entries (X : Mat)).mp X.property (typeDMatrixOpposite j) j
      simp only [typeDMatrixOpposite_opposite] at h
      exact hij₀ (by linarith)
    exact ⟨i, j, hij, hop, he⟩
  · rintro ⟨i, j, hij, hop, rfl⟩
    let χ := typeDWeightCoordinate typeDDiagonalDualBasis i -
      typeDWeightCoordinate typeDDiagonalDualBasis j
    let X : 𝔡 := ⟨typeDMatrixRootVector i j, typeDMatrixRootVector_mem i j⟩
    have hX : X ∈ weightSpace 𝔡 (χ : a → ℝ) := by
      apply (mem_weightSpace (χ : a → ℝ) X).mpr
      intro H
      apply Subtype.ext
      change ⁅((H : 𝔡) : Mat), typeDMatrixRootVector i j⁆ = χ H • typeDMatrixRootVector i j
      rw [typeD_diagonal_eq (H : 𝔡) H.property, lie_typeDMatrixRootVector]
      simp only [χ, LinearMap.sub_apply, typeDWeightCoordinate_apply]
      rfl
    have hX₀ : X ≠ 0 := by
      intro h
      have hz := congrArg (fun Y : 𝔡 ↦ (Y : Mat) i j) h
      change typeDMatrixRootVector i j i j = 0 at hz
      rw [typeDMatrixRootVector_apply i j hop] at hz
      exact one_ne_zero hz
    let α : Weight ℝ a 𝔡 := ⟨χ, fun h ↦ hX₀ (by
      simpa only [h, LieSubmodule.mem_bot] using weightSpace_le_genWeightSpace 𝔡 (χ : a → ℝ) hX)⟩
    have hα : α.IsNonZero := by
      intro hz
      obtain ⟨h, hh⟩ := signedDiagonalCoordinate_separates i j hij
      have he := congrFun hz (typeDDiagonalLinearEquiv h)
      change χ (typeDDiagonalLinearEquiv h) = 0 at he
      simp only [χ, LinearMap.sub_apply, typeDWeightCoordinate_apply,
        LinearEquiv.symm_apply_apply, sub_eq_zero] at he
      exact hh he
    exact ⟨⟨α, by simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ,
      true_and] using hα⟩, rfl⟩

end Langlands.ClassicalAndExceptionalGroups

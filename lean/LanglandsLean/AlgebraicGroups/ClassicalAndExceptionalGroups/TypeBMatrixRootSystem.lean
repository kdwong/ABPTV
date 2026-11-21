import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixCartan
import LanglandsLean.AlgebraicGroups.RootData.RecognizeTypeBRootSet
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Roots of the diagonal Cartan in the split odd orthogonal algebra

The nonzero roots are exactly the differences of diagonal entries at
positions distinct from their diagonal and opposite-transpose positions.
They are the signed coordinate functionals and their pairwise signed sums.
-/

noncomputable section

open Matrix LieAlgebra LieAlgebra.Orthogonal LieModule Module
open Langlands.RootData
open scoped Matrix

namespace Langlands.ClassicalAndExceptionalGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "J" => Unit ⊕ (ι ⊕ ι)
local notation "Mat" => Matrix J J ℝ
local notation "𝔟" => typeB ι ℝ
local notation "a" => typeBDiagonalCartan (ι := ι)

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] isCartanSubalgebra_typeBDiagonalCartan
  isTriangularizable_typeBDiagonalCartan

/-- The positive hyperbolic coordinates identify the diagonal Cartan with the coordinate space. -/
def typeBDiagonalLinearEquiv : (ι → ℝ) ≃ₗ[ℝ] a where
  toFun h := ⟨⟨diagonal (typeBDiagonalCoordinate h), typeB_diagonal_mem h⟩, isDiag_diagonal _⟩
  invFun H i := ((H : 𝔟) : Mat) (.inr (.inl i)) (.inr (.inl i))
  left_inv h := funext fun i ↦ diagonal_apply_eq (typeBDiagonalCoordinate h) (.inr (.inl i))
  right_inv H := Subtype.ext (Subtype.ext (typeB_diagonal_eq (H : 𝔟) H.property).symm)
  map_add' h k := by
    apply Subtype.ext
    apply Subtype.ext
    change diagonal (typeBDiagonalCoordinate (h + k)) =
      diagonal (typeBDiagonalCoordinate h) + diagonal (typeBDiagonalCoordinate k)
    have he : typeBDiagonalCoordinate (h + k) =
        fun i ↦ typeBDiagonalCoordinate h i + typeBDiagonalCoordinate k i := by
      funext i
      rcases i with u | i | i <;> simp [typeBDiagonalCoordinate, add_comm]
    rw [he, diagonal_add]
  map_smul' c h := by
    apply Subtype.ext
    apply Subtype.ext
    change diagonal (typeBDiagonalCoordinate (c • h)) = c • diagonal (typeBDiagonalCoordinate h)
    rw [← diagonal_smul]
    congr 1
    funext i
    rcases i with u | i | i <;> simp [typeBDiagonalCoordinate]

/-- The coordinate functionals on the diagonal Cartan. -/
def typeBDiagonalDualBasis : Basis ι ℝ (Dual ℝ a) :=
  ((Pi.basisFun ℝ ι).map typeBDiagonalLinearEquiv).dualBasis

theorem typeBDiagonalDualBasis_apply (i : ι) (H : a) :
    typeBDiagonalDualBasis i H = ((H : 𝔟) : Mat) (.inr (.inl i)) (.inr (.inl i)) := by
  rw [typeBDiagonalDualBasis, Basis.dualBasis_apply]
  change ((Pi.basisFun ℝ ι).repr (typeBDiagonalLinearEquiv.symm H)) i = _
  rw [Pi.basisFun_repr]
  rfl

private def typeBWeightCoordinate (e : Basis ι ℝ (Dual ℝ a)) : J → Dual ℝ a
  | .inl _ => 0
  | .inr (.inl i) => e i
  | .inr (.inr i) => -e i

private theorem typeBWeightCoordinate_apply (p : J) (H : a) :
    typeBWeightCoordinate typeBDiagonalDualBasis p H =
      typeBDiagonalCoordinate (typeBDiagonalLinearEquiv.symm H) p := by
  rcases p with u | i | i <;>
    simp [typeBWeightCoordinate, typeBDiagonalCoordinate, typeBDiagonalDualBasis_apply,
      typeBDiagonalLinearEquiv]

private theorem typeB_rootSet_eq_differences (e : Basis ι ℝ (Dual ℝ a)) :
    rootSetB e = {w | ∃ i j : J, i ≠ j ∧ i ≠ typeBMatrixOpposite j ∧
      w = typeBWeightCoordinate e i - typeBWeightCoordinate e j} := by
  ext w
  constructor
  · rintro (⟨i, ε, hε, rfl⟩ | ⟨i, j, hij, ε, η, hε, hη, rfl⟩)
    · rcases hε with rfl | rfl
      · exact ⟨.inr (.inl i), .inl (), by simp [typeBMatrixOpposite, typeBWeightCoordinate]⟩
      · exact ⟨.inr (.inr i), .inl (), by simp [typeBMatrixOpposite, typeBWeightCoordinate]⟩
    · rcases hε with rfl | rfl <;> rcases hη with rfl | rfl
      · exact ⟨.inr (.inl i), .inr (.inr j), by
          simp [typeBMatrixOpposite, typeBWeightCoordinate, hij, sub_neg_eq_add]⟩
      · exact ⟨.inr (.inl i), .inr (.inl j), by
          simp [typeBMatrixOpposite, typeBWeightCoordinate, hij, sub_eq_add_neg]⟩
      · exact ⟨.inr (.inr i), .inr (.inr j), by
          simp [typeBMatrixOpposite, typeBWeightCoordinate, hij, sub_neg_eq_add]⟩
      · exact ⟨.inr (.inr i), .inr (.inl j), by
          simp [typeBMatrixOpposite, typeBWeightCoordinate, hij, sub_eq_add_neg]⟩
  · rintro ⟨i, j, hij, hop, rfl⟩
    rcases i with u | i | i <;> rcases j with v | j | j
    · exact False.elim (hij (congrArg Sum.inl (Subsingleton.elim u v)))
    · exact Or.inl ⟨j, -1, Or.inr rfl, by simp [typeBWeightCoordinate]⟩
    · exact Or.inl ⟨j, 1, Or.inl rfl, by simp [typeBWeightCoordinate]⟩
    · exact Or.inl ⟨i, 1, Or.inl rfl, by simp [typeBWeightCoordinate]⟩
    · have h : i ≠ j := fun h ↦ hij (by rw [h])
      exact Or.inr ⟨i, j, h, 1, -1, Or.inl rfl, Or.inr rfl,
        by simp [typeBWeightCoordinate, sub_eq_add_neg]⟩
    · have h : i ≠ j := fun h ↦ hop (by rw [h]; rfl)
      exact Or.inr ⟨i, j, h, 1, 1, Or.inl rfl, Or.inl rfl,
        by simp [typeBWeightCoordinate, sub_neg_eq_add]⟩
    · exact Or.inl ⟨i, -1, Or.inr rfl, by simp [typeBWeightCoordinate]⟩
    · have h : i ≠ j := fun h ↦ hop (by rw [h]; rfl)
      exact Or.inr ⟨i, j, h, -1, -1, Or.inr rfl, Or.inr rfl,
        by simp [typeBWeightCoordinate, sub_eq_add_neg]⟩
    · have h : i ≠ j := fun h ↦ hij (by rw [h])
      exact Or.inr ⟨i, j, h, -1, 1, Or.inr rfl, Or.inl rfl,
        by simp [typeBWeightCoordinate, sub_neg_eq_add]⟩

variable [IsKilling ℝ (typeB ι ℝ)]

local instance : FiniteDimensional ℝ (typeB ι ℝ) := inferInstance

set_option maxHeartbeats 2500000 in
/-- The actual root set of the diagonal Cartan is the standard coordinate root set of type B.

Blueprint: classical_and_exceptional_groups.type_b_matrix_root_system
-/
theorem range_root_typeBDiagonalCartan :
    Set.range (IsKilling.rootSystem a).root = rootSetB typeBDiagonalDualBasis := by
  rw [typeB_rootSet_eq_differences]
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
        typeBWeightCoordinate typeBDiagonalDualBasis i -
          typeBWeightCoordinate typeBDiagonalDualBasis j := by
      ext H
      have h := IsKilling.lie_eq_smul_of_mem_rootSpace hX H
      have h := congrArg (fun Y : 𝔟 ↦ (Y : Mat) i j) h
      change ⁅((H : 𝔟) : Mat), (X : Mat)⁆ i j = α.val H * (X : Mat) i j at h
      rw [typeB_diagonal_eq (H : 𝔟) H.property, typeB_diagonal_bracket_entry] at h
      simp only [IsKilling.rootSystem_root_apply, LinearMap.sub_apply, typeBWeightCoordinate_apply]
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
    have hop : i ≠ typeBMatrixOpposite j := by
      rintro rfl
      have h := (mem_typeB_iff_opposite_entries _).mp X.property (typeBMatrixOpposite j) j
      simp only [typeBMatrixOpposite_opposite, typeBMatrixWeight_opposite] at h
      have hz : (X : Mat) (typeBMatrixOpposite j) j * typeBMatrixWeight j = 0 := by
        rw [mul_comm (typeBMatrixWeight j)] at h
        linarith
      exact hij₀ ((mul_eq_zero.mp hz).resolve_right (typeBMatrixWeight_ne_zero j))
    exact ⟨i, j, hij, hop, he⟩
  · rintro ⟨i, j, hij, hop, rfl⟩
    let χ := typeBWeightCoordinate typeBDiagonalDualBasis i -
      typeBWeightCoordinate typeBDiagonalDualBasis j
    let X : 𝔟 := ⟨typeBMatrixRootVector i j, typeBMatrixRootVector_mem i j⟩
    have hX : X ∈ weightSpace 𝔟 (χ : a → ℝ) := by
      apply (mem_weightSpace (χ : a → ℝ) X).mpr
      intro H
      apply Subtype.ext
      change ⁅((H : 𝔟) : Mat), typeBMatrixRootVector i j⁆ = χ H • typeBMatrixRootVector i j
      rw [typeB_diagonal_eq (H : 𝔟) H.property, lie_typeBMatrixRootVector]
      simp only [χ, LinearMap.sub_apply, typeBWeightCoordinate_apply]
      rfl
    have hX₀ : X ≠ 0 := by
      intro h
      have hz := congrArg (fun Y : 𝔟 ↦ (Y : Mat) i j) h
      change typeBMatrixRootVector i j i j = 0 at hz
      rw [typeBMatrixRootVector_apply i j hop] at hz
      exact one_ne_zero hz
    let α : Weight ℝ a 𝔟 := ⟨χ, fun h ↦ hX₀ (by
      simpa only [h, LieSubmodule.mem_bot] using weightSpace_le_genWeightSpace 𝔟 (χ : a → ℝ) hX)⟩
    have hα : α.IsNonZero := by
      intro hz
      obtain ⟨h, hh⟩ := typeBDiagonalCoordinate_separates i j hij
      have he := congrFun hz (typeBDiagonalLinearEquiv h)
      change χ (typeBDiagonalLinearEquiv h) = 0 at he
      simp only [χ, LinearMap.sub_apply, typeBWeightCoordinate_apply,
        LinearEquiv.symm_apply_apply, sub_eq_zero] at he
      exact hh he
    exact ⟨⟨α, by simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ,
      true_and] using hα⟩, rfl⟩

/-- The diagonal splitting Cartan of the split odd orthogonal Lie algebra has type B.

Blueprint: classical_and_exceptional_groups.type_b_matrix_root_system
-/
theorem exists_hasCartanType_typeBDiagonalCartan {n : ℕ} (hn : 0 < n)
    [IsKilling ℝ (typeB (Fin n) ℝ)] :
    ∃ b : (IsKilling.rootSystem (typeBDiagonalCartan (ι := Fin n))).Base,
      TauCeti.HasCartanType (IsKilling.rootSystem (typeBDiagonalCartan (ι := Fin n))) b (.B n) :=
  exists_hasCartanType_B_of_rootSetB _ hn typeBDiagonalDualBasis range_root_typeBDiagonalCartan

end Langlands.ClassicalAndExceptionalGroups

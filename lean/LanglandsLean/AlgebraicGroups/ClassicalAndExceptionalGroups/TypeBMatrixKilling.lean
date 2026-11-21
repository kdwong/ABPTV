import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixInvolution
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixRootSystem
import LanglandsLean.AlgebraicGroups.RootData.SplitCartanLieBasis
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanPositivity
import Mathlib.Algebra.Lie.CartanCriterion

/-! # Nondegeneracy of the Killing form in the split odd orthogonal algebra -/

noncomputable section

open Matrix LieAlgebra LieAlgebra.Orthogonal LieModule
open Langlands.RealCoveringGroups
open Langlands.RootData
open scoped Matrix

namespace Langlands.ClassicalAndExceptionalGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "J" => Unit ⊕ (ι ⊕ ι)
local notation "Mat" => Matrix J J ℝ
local notation "𝔟" => typeB ι ℝ

attribute [local instance] LieRing.ofAssociativeRing

/-- The split odd orthogonal matrix Lie algebra has zero center.

Blueprint: classical_and_exceptional_groups.type_b_matrix_killing
-/
theorem center_typeB_eq_bot : center ℝ 𝔟 = ⊥ := by
  apply bot_unique
  intro X hX
  have hc (Y : 𝔟) : ⁅Y, X⁆ = 0 := (mem_maxTrivSubmodule ℝ 𝔟 𝔟 X).mp hX Y
  let a := typeBDiagonalCartan (ι := ι)
  have ha : a.IsCartanSubalgebra := isCartanSubalgebra_typeBDiagonalCartan
  have hXdiag : (X : Mat).IsDiag := by
    change X ∈ a
    rw [← ha.self_normalizing]
    exact (a.mem_normalizer_iff' X).mpr fun Y _ ↦ by rw [hc]; exact a.zero_mem
  let h (i : ι) := (X : Mat) (.inr (.inl i)) (.inr (.inl i))
  have hdiag : (X : Mat) = diagonal (typeBDiagonalCoordinate h) :=
    typeB_diagonal_eq X hXdiag
  have hzero (i : ι) : h i = 0 := by
    let p : J := .inr (.inl i)
    let q : J := .inl ()
    let E : 𝔟 := ⟨typeBMatrixRootVector p q, typeBMatrixRootVector_mem p q⟩
    have hb : ⁅X, E⁆ = 0 := by rw [← lie_skew, hc, neg_zero]
    have hpq : p ≠ typeBMatrixOpposite q := by simp [p, q, typeBMatrixOpposite]
    have hbr := congrArg (fun Y : 𝔟 ↦ (Y : Mat) p q) hb
    change ⁅(X : Mat), typeBMatrixRootVector p q⁆ p q = 0 at hbr
    rw [hdiag, typeB_diagonal_bracket_entry, typeBMatrixRootVector_apply p q hpq] at hbr
    simpa [p, q, typeBDiagonalCoordinate] using hbr
  have hz : typeBDiagonalCoordinate h = 0 := by
    funext j
    rcases j with u | i | i <;> simp [typeBDiagonalCoordinate, hzero]
  change X = 0
  apply Subtype.ext
  rw [hdiag, hz]
  exact diagonal_zero

/-- The Killing form of the split odd orthogonal matrix Lie algebra is
nondegenerate.

Blueprint: classical_and_exceptional_groups.type_b_matrix_killing
-/
theorem isKilling_typeB : IsKilling ℝ 𝔟 := by
  have hp := posDef_derived_cartanForm_of_faithful_matrix (typeBMatrixInvolution (ι := ι))
    typeBMatrixFaithfulLieHom typeBMatrixFaithfulLieHom_injective
    typeBMatrixFaithfulLieHom_involution
  have hr := hasCentralRadical_of_posDef_derived_cartanForm typeBMatrixInvolution hp
  exact (hasTrivialRadical_iff_isKilling ℝ 𝔟).mp
    ⟨hr.radical_eq_center.trans center_typeB_eq_bot⟩

/-- A real simple Lie algebra with a splitting Cartan of type B is
isomorphic to the standard split odd orthogonal Lie algebra by an
isomorphism carrying its specified Cartan onto the diagonal Cartan.

Blueprint: classical_and_exceptional_groups.type_b_matrix_killing
-/
theorem exists_lieEquiv_typeB_map_cartan_of_hasCartanType
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsSimple ℝ L]
    {a : LieSubalgebra ℝ L} [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    {r : ℕ} (hr : 0 < r) (b : (IsKilling.rootSystem a).Base)
    (hb : TauCeti.HasCartanType (IsKilling.rootSystem a) b (.B r)) :
    ∃ d : L ≃ₗ⁅ℝ⁆ typeB (Fin r) ℝ, a.map d.toLieHom = typeBDiagonalCartan := by
  let : IsKilling ℝ (typeB (Fin r) ℝ) := isKilling_typeB
  let : (typeBDiagonalCartan (ι := Fin r)).IsCartanSubalgebra :=
    isCartanSubalgebra_typeBDiagonalCartan
  let : IsTriangularizable ℝ (typeBDiagonalCartan (ι := Fin r)) (typeB (Fin r) ℝ) :=
    isTriangularizable_typeBDiagonalCartan
  obtain ⟨b', hb'⟩ := exists_hasCartanType_typeBDiagonalCartan hr
  exact exists_lieEquiv_map_cartan_of_hasCartanType b b' (.B r) hb hb'

end Langlands.ClassicalAndExceptionalGroups

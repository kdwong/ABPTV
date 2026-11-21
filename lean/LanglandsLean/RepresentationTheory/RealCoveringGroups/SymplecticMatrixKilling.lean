import LanglandsLean.AlgebraicGroups.RootData.SplitCartanLieBasis
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanPositivity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixRootSystem

/-! # Nondegeneracy of the Killing form and the split Lie algebra of type C -/

noncomputable section

open Matrix LieAlgebra LieModule
open Langlands.RootData
open scoped Matrix

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "J" => ι ⊕ ι
local notation "SMat" => Matrix J J ℝ
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp ι ℝ

attribute [local instance] LieRing.ofAssociativeRing

private theorem transpose_mem_symplecticLie (X : 𝔰𝔭) : (X : SMat)ᵀ ∈ 𝔰𝔭 := by
  have hx := X.property
  rw [← fromBlocks_toBlocks (X : SMat), fromBlocks_mem_symplecticLie_iff] at hx
  rw [← fromBlocks_toBlocks (X : SMat), fromBlocks_transpose, fromBlocks_mem_symplecticLie_iff]
  obtain ⟨hD, hB, hC⟩ := hx
  exact ⟨by rw [hD, transpose_neg, transpose_transpose], by simp [hC], by simp [hB]⟩

/-- Negative transpose on the real symplectic Lie algebra in the
standard symplectic coordinates.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
def symplecticNegativeTranspose : 𝔰𝔭 ≃ₗ⁅ℝ⁆ 𝔰𝔭 where
  toFun X := ⟨-(X : SMat)ᵀ, (𝔰𝔭).neg_mem (transpose_mem_symplecticLie X)⟩
  invFun X := ⟨-(X : SMat)ᵀ, (𝔰𝔭).neg_mem (transpose_mem_symplecticLie X)⟩
  left_inv X := Subtype.ext (by change -(-(X : SMat)ᵀ)ᵀ = (X : SMat); simp)
  right_inv X := Subtype.ext (by change -(-(X : SMat)ᵀ)ᵀ = (X : SMat); simp)
  map_add' X Y := Subtype.ext (by
    change -((X : SMat) + (Y : SMat))ᵀ = -(X : SMat)ᵀ + -(Y : SMat)ᵀ
    rw [transpose_add, neg_add])
  map_smul' c X := Subtype.ext (by
    change -(c • (X : SMat))ᵀ = c • -(X : SMat)ᵀ
    rw [transpose_smul, smul_neg])
  map_lie' {X Y} := Subtype.ext (by
    change -((X : SMat) * (Y : SMat) - (Y : SMat) * (X : SMat))ᵀ =
      (-(X : SMat)ᵀ) * (-(Y : SMat)ᵀ) - (-(Y : SMat)ᵀ) * (-(X : SMat)ᵀ)
    rw [transpose_sub, transpose_mul, transpose_mul, neg_mul_neg, neg_mul_neg, neg_sub])

/-- The center of the real symplectic matrix Lie algebra is zero.

Blueprint: unitary_shimura.symplectic_matrix_killing
-/
theorem center_sp_eq_bot : center ℝ 𝔰𝔭 = ⊥ := by
  apply bot_unique
  intro X hX
  have hc (Y : 𝔰𝔭) : ⁅Y, X⁆ = 0 := (mem_maxTrivSubmodule ℝ 𝔰𝔭 𝔰𝔭 X).mp hX Y
  let a := symplecticDiagonalCartan (ι := ι)
  have ha : a.IsCartanSubalgebra := isCartanSubalgebra_symplecticDiagonalCartan
  have hXdiag : (X : SMat).IsDiag := by
    change X ∈ a
    rw [← ha.self_normalizing]
    exact (a.mem_normalizer_iff' X).mpr fun Y _ ↦ by rw [hc]; exact a.zero_mem
  let h (i : ι) := (X : SMat) (.inl i) (.inl i)
  have hdiag : (X : SMat) = diagonal (symplecticDiagonalCoordinate h) :=
    diagonal_eq_symplecticDiagonalCoordinate X hXdiag
  have hzero (i : ι) : h i = 0 := by
    let p : J := .inl i
    let q : J := .inr i
    let E : 𝔰𝔭 := ⟨symplecticMatrixRootVector p q, symplecticMatrixRootVector_mem p q⟩
    have hb : ⁅X, E⁆ = 0 := by rw [← lie_skew, hc, neg_zero]
    have hbr := congrArg (fun Y : 𝔰𝔭 ↦ (Y : SMat) p q) hb
    change ⁅(X : SMat), symplecticMatrixRootVector p q⁆ p q = 0 at hbr
    rw [hdiag, symplectic_diagonal_bracket_entry, symplecticMatrixRootVector_apply p q] at hbr
    change (h i - -h i) * 1 = 0 at hbr
    linarith
  have hz : symplecticDiagonalCoordinate h = 0 := by
    funext p
    rcases p with i | i <;> simp [symplecticDiagonalCoordinate, hzero]
  change X = 0
  apply Subtype.ext
  rw [hdiag, hz]
  exact diagonal_zero

/-- The real symplectic matrix Lie algebra has nondegenerate Killing form.

Blueprint: unitary_shimura.symplectic_matrix_killing
-/
theorem isKilling_sp : IsKilling ℝ 𝔰𝔭 := by
  let θ := symplecticNegativeTranspose (ι := ι)
  have hp := posDef_derived_cartanForm_of_faithful_matrix θ (𝔰𝔭).incl
    (fun _ _ h ↦ Subtype.ext h) (fun _ ↦ rfl)
  have hr := hasCentralRadical_of_posDef_derived_cartanForm θ hp
  exact (hasTrivialRadical_iff_isKilling ℝ 𝔰𝔭).mp ⟨hr.radical_eq_center.trans center_sp_eq_bot⟩

/-- A simple real Lie algebra with a splitting Cartan of type C is
isomorphic to the standard real symplectic Lie algebra by an isomorphism
carrying its specified Cartan onto the diagonal Cartan.

Blueprint: unitary_shimura.symplectic_matrix_killing
-/
theorem exists_lieEquiv_sp_map_cartan_of_hasCartanType
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsSimple ℝ L]
    {a : LieSubalgebra ℝ L} [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    {r : ℕ} (b : (IsKilling.rootSystem a).Base)
    (hb : TauCeti.HasCartanType (IsKilling.rootSystem a) b (.C r)) :
    ∃ d : L ≃ₗ⁅ℝ⁆ LieAlgebra.Symplectic.sp (Fin r) ℝ,
      a.map d.toLieHom = symplecticDiagonalCartan := by
  let a' := symplecticDiagonalCartan (ι := Fin r)
  let : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
  let : a'.IsCartanSubalgebra := isCartanSubalgebra_symplecticDiagonalCartan
  let : IsTriangularizable ℝ a' (LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
    isTriangularizable_symplecticDiagonalCartan
  obtain ⟨b', hb'⟩ := exists_hasCartanType_C_of_symplecticLieEquiv a'
    LieEquiv.refl (fun _ ↦ Iff.rfl)
  exact exists_lieEquiv_map_cartan_of_hasCartanType b b' (.C r) hb hb'

end Langlands.RealCoveringGroups

import LanglandsLean.AlgebraicGroups.RootData.SplitCartanLieBasis
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixKilling
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeDMatrixRootSystem
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalWeylCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixKilling
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADiagonalOrderedRootBase
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixCentralRadical

/-! # The splitting Cartans of the standard simple Lie algebras of types A and D -/

noncomputable section

open Matrix LieAlgebra LieAlgebra.Orthogonal LieModule
open Langlands.ClassicalAndExceptionalGroups Langlands.RootData
open scoped Matrix

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

section EvenOrthogonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

local notation "J" => ι ⊕ ι
local notation "Mat" => Matrix J J ℝ
local notation "𝔡" => typeD ι ℝ

private theorem center_typeD_eq_bot : center ℝ 𝔡 = ⊥ := by
  apply bot_unique
  intro X hX
  have hc (Y : 𝔡) : ⁅Y, X⁆ = 0 := (mem_maxTrivSubmodule ℝ 𝔡 𝔡 X).mp hX Y
  let a := typeDDiagonalCartan (ι := ι)
  have ha : a.IsCartanSubalgebra := isCartanSubalgebra_typeDDiagonalCartan
  have hXdiag : (X : Mat).IsDiag := by
    change X ∈ a
    rw [← ha.self_normalizing]
    exact (a.mem_normalizer_iff' X).mpr fun Y _ ↦ by rw [hc]; exact a.zero_mem
  let h (i : ι) := (X : Mat) (.inl i) (.inl i)
  have hdiag : (X : Mat) = diagonal (typeDDiagonalCoordinate h) :=
    typeD_diagonal_eq X hXdiag
  have hweight (p q : J) (hpq : p ≠ typeDMatrixOpposite q) :
      typeDDiagonalCoordinate h p = typeDDiagonalCoordinate h q := by
    let E : 𝔡 := ⟨typeDMatrixRootVector p q, typeDMatrixRootVector_mem p q⟩
    have hb : ⁅X, E⁆ = 0 := by rw [← lie_skew, hc, neg_zero]
    have he := congrArg (fun Y : 𝔡 ↦ (Y : Mat) p q) hb
    change ⁅(X : Mat), typeDMatrixRootVector p q⁆ p q = 0 at he
    rw [hdiag, typeD_diagonal_bracket_entry, typeDMatrixRootVector_apply p q hpq,
      mul_one] at he
    exact sub_eq_zero.mp he
  have hzero (i : ι) : h i = 0 := by
    obtain ⟨j, hji⟩ := exists_ne i
    have hminus : h i = h j := hweight (.inl i) (.inl j) (by simp [typeDMatrixOpposite])
    have hplus : h i = -h j :=
      hweight (.inl i) (.inr j) (by simpa [typeDMatrixOpposite] using hji.symm)
    linarith
  have hz : typeDDiagonalCoordinate h = 0 := by
    funext j
    rcases j with i | i <;> simp [typeDDiagonalCoordinate, hzero]
  change X = 0
  apply Subtype.ext
  rw [hdiag, hz]
  exact diagonal_zero

/-- The split even orthogonal Lie algebra in dimension at least four has
nondegenerate Killing form.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem isKilling_typeDMatrix : IsKilling ℝ 𝔡 := by
  let ξ := typeDMatrixInvolution (ι := ι)
  let i : 𝔡 →ₗ⁅ℝ⁆ Mat := (𝔡).incl
  have hp := posDef_derived_cartanForm_of_faithful_matrix ξ i Subtype.val_injective
    typeDMatrixInvolution_matrix
  have hr := hasCentralRadical_of_posDef_derived_cartanForm ξ hp
  exact (hasTrivialRadical_iff_isKilling ℝ 𝔡).mp
    ⟨hr.radical_eq_center.trans center_typeD_eq_bot⟩

end EvenOrthogonal

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsSimple ℝ L]
  {a : LieSubalgebra ℝ L} [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]

/-- A given splitting Cartan of type A is carried to the trace-zero
diagonal Cartan by a Lie algebra isomorphism.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_lieEquiv_typeA_map_cartan_of_hasCartanType
    {r : ℕ} (b : (IsKilling.rootSystem a).Base)
    (hb : TauCeti.HasCartanType (IsKilling.rootSystem a) b (.A r)) :
    ∃ d : L ≃ₗ⁅ℝ⁆ SpecialLinear.sl (Fin (r + 1)) ℝ,
      a.map d.toLieHom = typeADiagonalLieCartan := by
  let M := SpecialLinear.sl (Fin (r + 1)) ℝ
  let c : LieSubalgebra ℝ M := typeADiagonalLieCartan
  let : IsKilling ℝ M := isKilling_typeASpecialLinear
  let : c.IsCartanSubalgebra := typeADiagonalLieCartan_isCartan
  let : IsTriangularizable ℝ c M := isTriangularizable_typeADiagonalLieCartan
  obtain ⟨b', e, _, he⟩ :=
    exists_typeADiagonalCartanIn_based_typeA (LieEquiv.refl : M ≃ₗ⁅ℝ⁆ M) c
      (fun _ ↦ Iff.rfl)
  exact exists_lieEquiv_map_cartan_of_hasCartanType b b' (.A r) hb ⟨e, he⟩

/-- A given splitting Cartan of type D in rank at least four is carried
to the diagonal Cartan of the split even orthogonal Lie algebra.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_lieEquiv_typeD_map_cartan_of_hasCartanType
    {r : ℕ} (hr : 4 ≤ r) (b : (IsKilling.rootSystem a).Base)
    (hb : TauCeti.HasCartanType (IsKilling.rootSystem a) b (.D r)) :
    ∃ d : L ≃ₗ⁅ℝ⁆ typeD (Fin r) ℝ, a.map d.toLieHom = typeDDiagonalCartan := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = n + 2 := ⟨r - 2, by omega⟩
  let M := typeD (Fin (n + 2)) ℝ
  let c : LieSubalgebra ℝ M := typeDDiagonalCartan
  let : Nontrivial (Fin (n + 2)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let : IsKilling ℝ M := isKilling_typeDMatrix
  let : c.IsCartanSubalgebra := isCartanSubalgebra_typeDDiagonalCartan
  let : IsTriangularizable ℝ c M := isTriangularizable_typeDDiagonalCartan
  obtain ⟨b', e, he, _⟩ :=
    exists_typeD_base_with_signed_reflections (P := IsKilling.rootSystem c) (by omega)
      typeDDiagonalDualBasis range_root_typeDDiagonalCartan
  exact exists_lieEquiv_map_cartan_of_hasCartanType b b' (.D (n + 2)) hb ⟨e, he⟩

/-- The canonical classical Cartan type determines a standard matrix
Lie algebra and a Lie isomorphism respecting the specified Cartan.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_classical_matrixLieEquiv_map_cartan
    (b : (IsKilling.rootSystem a).Base) {t : TauCeti.DynkinType} (ht : t.Valid)
    (hb : TauCeti.HasCartanType (IsKilling.rootSystem a) b t)
    (hc : (∃ r, t = .A r) ∨ (∃ r, t = .B r) ∨ (∃ r, t = .C r) ∨ (∃ r, t = .D r)) :
    (∃ r, 1 ≤ r ∧ ∃ d : L ≃ₗ⁅ℝ⁆ SpecialLinear.sl (Fin (r + 1)) ℝ,
      a.map d.toLieHom = typeADiagonalLieCartan) ∨
    (∃ r, 2 ≤ r ∧ ∃ d : L ≃ₗ⁅ℝ⁆ typeB (Fin r) ℝ,
      a.map d.toLieHom = typeBDiagonalCartan) ∨
    (∃ r, 3 ≤ r ∧ ∃ d : L ≃ₗ⁅ℝ⁆ LieAlgebra.Symplectic.sp (Fin r) ℝ,
      a.map d.toLieHom = symplecticDiagonalCartan) ∨
    (∃ r, 4 ≤ r ∧ ∃ d : L ≃ₗ⁅ℝ⁆ typeD (Fin r) ℝ,
      a.map d.toLieHom = typeDDiagonalCartan) := by
  rcases hc with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact Or.inl ⟨r, ht, exists_lieEquiv_typeA_map_cartan_of_hasCartanType b hb⟩
  · have hr : 2 ≤ r := ht
    exact Or.inr (Or.inl ⟨r, hr, exists_lieEquiv_typeB_map_cartan_of_hasCartanType
      (by omega) b hb⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨r, ht, exists_lieEquiv_sp_map_cartan_of_hasCartanType b hb⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨r, ht, exists_lieEquiv_typeD_map_cartan_of_hasCartanType ht b hb⟩))

end Langlands.RealCoveringGroups

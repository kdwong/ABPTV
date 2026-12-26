import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalBlockSubgroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalCayleyChart
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactLieAlgebra

/-! # Exponential lines in the orthogonal block subgroup -/

noncomputable section

open Matrix Module
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator TensorProduct Topology

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley
set_option quotPrecheck false

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Commuting with the block sign involution is equivalent to zero
entries across the two coordinate blocks.

Blueprint: unitary_shimura.type_a_orthogonal_block_exponential
-/
theorem commute_typeABlockDiagonal_iff {F : Type*} [Field F] [CharZero F]
    (A : Finset J) (X : Matrix J J F) :
    Commute X (Matrix.diagonal fun i ↦ if i ∈ A then (1 : F) else -1) ↔
      ∀ i j : J, ¬ (i ∈ A ↔ j ∈ A) → X i j = 0 := by
  constructor
  · intro h i j hij
    have he := congrArg (fun D : Matrix J J F ↦ D i j) h.eq
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · exact (hij (iff_of_true hi hj)).elim
    · exact CharZero.neg_eq_self_iff.mp (by simpa only [hi, hj, if_true, if_false,
        mul_neg_one, one_mul] using he)
    · exact CharZero.eq_neg_self_iff.mp (by simpa only [hi, hj, if_true, if_false,
        mul_one, neg_one_mul] using he)
    · exact (hij (iff_of_false hi hj)).elim
  · intro h
    change X * Matrix.diagonal (fun i ↦ if i ∈ A then (1 : F) else -1) =
      Matrix.diagonal (fun i ↦ if i ∈ A then (1 : F) else -1) * X
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simp [hi, hj]
    · rw [h i j (fun he ↦ hj (he.mp hi)), zero_mul, mul_zero]
    · rw [h i j (fun he ↦ hi (he.mpr hj)), zero_mul, mul_zero]
    · simp [hi, hj]

local notation "M" => Matrix J J ℝ
local notation "SO" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₛ" => 𝓘(ℝ, ↥S)
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "𝔨" => GroupLieAlgebra Iₛ SO
local notation "ιₛ" => ((GeneralLinearGroup.det.comp (K).subtype).ker.subtype.comp
  (typeASpecialOrthogonalToDeterminantKernel (J := J)))

local instance blockMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ _
local instance blockSkewComplete : CompleteSpace ↥S :=
  completeSpace_coe_iff_isComplete.mpr (S).complete_of_finiteDimensional

set_option backward.isDefEq.respectTransparency false in
private theorem typeASpecialOrthogonal_lieGroupExp_matrix (X : 𝔨) (t : ℝ) :
    ((lieGroupExp (I := Iₛ) (t • X) : SO) : M) =
      NormedSpace.exp (t • ((2 : ℝ) • ((show ↥S from X) : M))) := by
  let q : SO →* Mˣ := (Matrix.specialOrthogonalGroup J ℝ).subtype.toHomUnits
  have hq : ContMDiff Iₛ Iₘ ∞ q := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact contMDiff_specialOrthogonalCayley_coe (J := J)
  let D : 𝔨 →ₗ⁅ℝ⁆ M := LieGroups.unitsLieAlgebraEquiv.toLieHom.comp (LieGroups.homLieHom q hq)
  let γ (u : ℝ) : SO := lieGroupExp (I := Iₛ) (u • X)
  have hγ (u : ℝ) : (γ u : M) = NormedSpace.exp (u • D X) := by
    change (q (lieGroupExp (I := Iₛ) (u • X)) : M) = _
    rw [lieGroupExp_naturality q hq, units_val_lieGroupExp]
    change NormedSpace.exp (D (u • X)) = _
    rw [map_smul]
  have hm := hasDerivAt_specialOrthogonalCayley_curve γ (contMDiff_lieGroupExp_smul X)
    (by simp [γ, lieGroupExp_zero])
  rw [show mfderiv 𝓘(ℝ, ℝ) Iₛ γ 0 (1 : ℝ) = X from mfderiv_lieGroupExp_smul_zero X] at hm
  have he : HasDerivAt (fun u ↦ (γ u : M)) (D X) 0 := by
    rw [funext hγ]
    have h := hasDerivAt_exp_smul_const (D X) (0 : ℝ)
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] using h
  have hD : D X = (2 : ℝ) • ((show ↥S from X) : M) := he.unique hm
  exact (hγ t).trans (by rw [hD])

set_option backward.isDefEq.respectTransparency false in
/-- The exponential of a skew tangent with zero entries across the
blocks belongs to the actual orthogonal block subgroup.

Blueprint: unitary_shimura.type_a_orthogonal_block_exponential
-/
theorem typeASpecialOrthogonal_lieGroupExp_mem_block (A : Finset J) (X : 𝔨)
    (hX : ∀ i j : J, ¬ (i ∈ A ↔ j ∈ A) → ((show ↥S from X) : M) i j = 0) (t : ℝ) :
    ιₛ (lieGroupExp (I := Iₛ) (t • X)) ∈ typeAOrthogonalBlockSubgroup A := by
  have hc := (commute_typeABlockDiagonal_iff A ((show ↥S from X) : M)).mpr hX
  have hm : Commute ((lieGroupExp (I := Iₛ) (t • X) : SO) : M)
      (Matrix.diagonal fun i ↦ if i ∈ A then (1 : ℝ) else -1) := by
    rw [typeASpecialOrthogonal_lieGroupExp_matrix X t]
    exact ((hc.smul_left (2 : ℝ)).smul_left t).exp_left
  apply (mem_typeAOrthogonalBlockSubgroup_iff _ _).mpr
  exact (commute_typeABlockDiagonal_iff _ _).mp hm

set_option backward.isDefEq.respectTransparency false in
/-- Block invariance annihilates the original differentiated action of
every real block skew tangent.

Blueprint: unitary_shimura.type_a_orthogonal_block_exponential
-/
theorem typeABlockInvariantLinearMap_annihilates_real_differential
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ SO V)
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ) hV ρ)
    (A : Finset J) (l : V →ₗ[ℂ] ℂ)
    (hl : ∀ g : SO, ιₛ g ∈ typeAOrthogonalBlockSubgroup A → ∀ v : V, l (ρ g v) = l v)
    (X : 𝔨) (hX : ∀ i j : J, ¬ (i ∈ A ↔ j ∈ A) → ((show ↥S from X) : M) i j = 0)
    (v : V) : l (finiteRepresentationDifferential hV ρ hρ X v) = 0 := by
  let γ (t : ℝ) : SO := lieGroupExp (I := Iₛ) (t • X)
  have hγ₀ : γ 0 = 1 := by simp [γ, lieGroupExp_zero]
  have hXγ : rootCompactGenerator (I := Iₛ) γ hγ₀ = X := mfderiv_lieGroupExp_smul_zero X
  let := hV
  let F := Fin (Module.finrank ℂ V) → ℂ
  let e : V ≃ₗ[ℂ] F := (Module.finBasis ℂ V).equivFun
  let E : F →L[ℝ] ℂ := ((l.comp e.symm.toLinearMap).restrictScalars ℝ).toContinuousLinearMap
  have h := E.hasFDerivAt.comp_hasDerivAt 0
    (orbit_hasDerivAt_zero hV ρ hρ e γ (contMDiff_lieGroupExp_smul X) hγ₀ v)
  have he : (E : F → ℂ) ∘ (fun t : ℝ ↦ e (ρ (γ t) v)) = fun _ ↦ l v := by
    funext t
    change l (e.symm (e (ρ (γ t) v))) = l v
    rw [e.symm_apply_apply]
    exact hl (γ t) (typeASpecialOrthogonal_lieGroupExp_mem_block A X hX t) v
  rw [he] at h
  have hd := h.unique (hasDerivAt_const (0 : ℝ) (l v))
  change l (e.symm (e (finiteOrbitDerivative hV ρ v (rootCompactGenerator γ hγ₀)))) = 0 at hd
  rw [e.symm_apply_apply, hXγ] at hd
  exact hd

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- With the literal matrix complexification of the compact weights,
a block-invariant functional annihilates the complex block Lie action.

Blueprint: unitary_shimura.type_a_orthogonal_block_exponential
-/
theorem exists_typeABlockInvariantLinearMap_annihilates_complex_differential
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ SO V)
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ) hV ρ)
    (A : Finset J) :
    ∃ φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so J ℂ,
      (∀ (z : ℂ) (X : 𝔨) (i j : J), (φ (z ⊗ₜ[ℝ] X) : Matrix J J ℂ) i j =
        z * (((2 : ℝ) • ((show ↥S from X) : M)) i j : ℝ)) ∧
      ∀ (l : V →ₗ[ℂ] ℂ),
        (∀ g : SO, ιₛ g ∈ typeAOrthogonalBlockSubgroup A → ∀ v : V, l (ρ g v) = l v) →
        ∀ Y : LieAlgebra.Orthogonal.so J ℂ,
          Commute (Y : Matrix J J ℂ) (Matrix.diagonal fun i ↦ if i ∈ A then (1 : ℂ) else -1) →
            ∀ v : V, l (complexifiedFiniteRepresentationDifferential hV ρ hρ (φ.symm Y) v) = 0 := by
  obtain ⟨d, hd⟩ := exists_specialOrthogonalCayleyLieEquiv_so (J := J)
  obtain ⟨φ, hφ⟩ := exists_complexification_orthogonal_so_equiv_of_lieEquiv d
  refine ⟨φ, fun z X i j ↦ (hφ z X i j).trans ?_, ?_⟩
  · rw [hd]
  · intro l hl Y hY v
    let x := φ.symm Y
    let U := complexificationPart Complex.reLm x
    let W := complexificationPart Complex.imLm x
    have hx : x = (1 : ℂ) ⊗ₜ[ℝ] U + Complex.I ⊗ₜ[ℝ] W := complexification_eq_parts x
    have hY₀ := (commute_typeABlockDiagonal_iff A (Y : Matrix J J ℂ)).mp hY
    have hz (i j : J) (hij : ¬ (i ∈ A ↔ j ∈ A)) :
        (((d U : M) i j : ℝ) : ℂ) + Complex.I * (((d W : M) i j : ℝ) : ℂ) = 0 := by
      have he : (φ x : Matrix J J ℂ) i j = 0 := by
        change (φ (φ.symm Y) : Matrix J J ℂ) i j = 0
        rw [φ.apply_symm_apply]
        exact hY₀ i j hij
      rw [hx, map_add] at he
      change (φ ((1 : ℂ) ⊗ₜ[ℝ] U) : Matrix J J ℂ) i j +
        (φ (Complex.I ⊗ₜ[ℝ] W) : Matrix J J ℂ) i j = 0 at he
      simpa only [hφ, one_mul] using he
    have hU (i j : J) (hij : ¬ (i ∈ A ↔ j ∈ A)) : ((show ↥S from U) : M) i j = 0 := by
      have hu : (d U : M) i j = 0 := by simpa using congrArg Complex.re (hz i j hij)
      rw [hd, Matrix.smul_apply, smul_eq_mul] at hu
      exact (mul_eq_zero.mp hu).resolve_left (by norm_num)
    have hW (i j : J) (hij : ¬ (i ∈ A ↔ j ∈ A)) : ((show ↥S from W) : M) i j = 0 := by
      have hw : (d W : M) i j = 0 := by simpa using congrArg Complex.im (hz i j hij)
      rw [hd, Matrix.smul_apply, smul_eq_mul] at hw
      exact (mul_eq_zero.mp hw).resolve_left (by norm_num)
    change l (complexifiedFiniteRepresentationDifferential hV ρ hρ x v) = 0
    rw [hx, map_add, complexifiedFiniteRepresentationDifferential_tmul,
      complexifiedFiniteRepresentationDifferential_tmul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, map_add, map_smul, map_smul,
      typeABlockInvariantLinearMap_annihilates_real_differential hV ρ hρ A l hl U hU v,
      typeABlockInvariantLinearMap_annihilates_real_differential hV ρ hρ A l hl W hW v,
      smul_zero, smul_zero, add_zero]

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticFamilyDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticOrthogonalComplexAction

/-! # The matrix differential of the compact symplectic group -/

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "R" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "KC" => symplecticOrthogonalSubgroup ι

attribute [local instance] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A faithful smooth homomorphism into a finite-dimensional real normed
algebra has an injective Lie differential, computed on smooth curves. -/
theorem exists_faithfulMatrixLieDifferential
    {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [LieGroup I ∞ K] [T2Space K]
    {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [FiniteDimensional ℝ B]
    (q : K →* B) (hq : ContMDiff I 𝓘(ℝ, B) ∞ q) (hqi : Function.Injective q) :
    ∃ D : GroupLieAlgebra I K →ₗ⁅ℝ⁆ B, Function.Injective D ∧
      ∀ (η : ℝ → K) (_hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1),
        HasDerivAt (fun t ↦ q (η t)) (D (rootCompactGenerator η h₀)) 0 := by
  let ρ := q.toHomUnits
  have hρ : ContMDiff I 𝓘(ℝ, B) ∞ ρ := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact hq
  have hρi : Function.Injective ρ := fun x y he ↦ hqi (congrArg (fun u : Bˣ ↦ (u : B)) he)
  let : Finite ρ.ker := by
    rw [ρ.ker_eq_bot_iff.mpr hρi]
    infer_instance
  let D : GroupLieAlgebra I K →ₗ⁅ℝ⁆ B :=
    LieGroups.unitsLieAlgebraEquiv.toLieHom.comp (LieGroups.homLieHom ρ hρ)
  refine ⟨D, LieGroups.unitsLieAlgebraEquiv.injective.comp
    (injective_mfderiv_of_finite_ker ρ hρ), ?_⟩
  intro η hs h₀
  have hη : HasDerivAt (fun t ↦ (ρ (η t) : B))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, B) (fun t ↦ (ρ (η t) : B)) 0 (1 : ℝ)) 0 :=
    (((hq.comp hs).mdifferentiableAt (by simp)).differentiableAt.hasDerivAt).congr_deriv
      (by rw [mfderiv_eq_fderiv]; rfl)
  have hD : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, B) (fun t ↦ (ρ (η t) : B)) 0 (1 : ℝ) =
      D (rootCompactGenerator η h₀) := by
    have h₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I η 0 := hs.mdifferentiableAt (by simp)
    have h₂ : MDifferentiableAt I 𝓘(ℝ, B) (fun g ↦ (ρ g : B)) (1 : K) :=
      hq.mdifferentiableAt (by simp)
    have h := mfderiv_comp_apply_of_eq (0 : ℝ) h₂ h₁ h₀ (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, B) ((fun g : K ↦ (ρ g : B)) ∘ η) 0 (1 : ℝ) = _
    rw [h, rootCompactGenerator_eq_mfderiv]
    have h₃ : MDifferentiableAt I 𝓘(ℝ, B) ρ (1 : K) := hρ.mdifferentiableAt (by simp)
    have h₄ : MDifferentiableAt 𝓘(ℝ, B) 𝓘(ℝ, B) (fun u : Bˣ ↦ (u : B)) (1 : Bˣ) :=
      (Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).mdifferentiableAt (by simp)
    change mfderiv I 𝓘(ℝ, B) ((Units.val : Bˣ → B) ∘ ρ) (1 : K)
      (mfderiv 𝓘(ℝ, ℝ) I η 0 (1 : ℝ)) = _
    rw [mfderiv_comp_apply_of_eq (1 : K) h₄ h₃ (map_one ρ)]
    rw [← LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val]
    rfl
  rwa [hD] at hη

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup ι)]
  [T2Space ↥(symplecticOrthogonalSubgroup ι)]

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- For the compact symplectic matrix subgroup, smooth real matrix entries
give a faithful matrix Lie differential and its derivative along curves.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem exists_typeC_compactMatrixLieDifferential
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q)) :
    ∃ D : GroupLieAlgebra I KC →ₗ⁅ℝ⁆ R, Function.Injective D ∧
      ∀ (η : ℝ → KC) (_hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1),
        HasDerivAt (fun t ↦ (η t).val.val) (D (rootCompactGenerator η h₀)) 0 := by
  let : CompleteSpace R := FiniteDimensional.complete ℝ _
  let q : KC →* R := (symplecticGroup ι ℝ).subtype.comp (KC).subtype
  let L : ((ι ⊕ ι) → (ι ⊕ ι) → ℝ) →L[ℝ] R :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hq : ContMDiff I 𝓘(ℝ, R) ∞ q := by
    have h : ContMDiff I 𝓘(ℝ, (ι ⊕ ι) → (ι ⊕ ι) → ℝ) ∞
        (fun g : KC ↦ fun p q ↦ g.val.val p q) := by
      exact contMDiff_pi_space.mpr fun p ↦ contMDiff_pi_space.mpr (hEntry p)
    exact L.contMDiff.comp h
  have hqi : Function.Injective q := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    exact he
  exact exists_faithfulMatrixLieDifferential q hq hqi

local notation "B" => Matrix ι ι ℂ
local notation "C" => (symplecticOrthogonalComplexMatrix (ι := ι))

/-- The matrix of the compact symplectic action in the coordinates $x-iy$.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
def typeCConjugateComplexMatrix : KC →* B := (starRingEnd ℂ).mapMatrix.toMonoidHom.comp C

local notation "Q" => (typeCConjugateComplexMatrix (ι := ι))

omit [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [T2Space ↥(symplecticOrthogonalSubgroup ι)] in
/-- The entries in the conjugate coordinates are obtained from the two real blocks.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem typeCConjugateComplexMatrix_entry (g : KC) (i j : ι) :
    Q g i j = (g.val.val (.inl i) (.inl j) : ℂ) -
      Complex.I * (g.val.val (.inr i) (.inl j) : ℂ) := by
  change star (C g i j) = _
  rw [symplecticOrthogonalComplexMatrix_entry, star_add, star_mul]
  simp [sub_eq_add_neg, mul_comm]

omit [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [T2Space ↥(symplecticOrthogonalSubgroup ι)] in
/-- The conjugate complex compact action sends inversion to conjugate transposition.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem typeCConjugateComplexMatrix_inv (g : KC) : Q g⁻¹ = (Q g)ᴴ := by
  have hg : (g.val : R) * (g.val : R)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp g.property
  have ht : (g⁻¹ : KC).val.val = (g.val : R)ᵀ := by
    change ((g.val⁻¹ : symplecticGroup ι ℝ) : R) = _
    rw [SymplecticGroup.coe_inv', Matrix.inv_eq_right_inv hg]
  ext i j
  rw [typeCConjugateComplexMatrix_entry, ht, Matrix.conjTranspose_apply,
    typeCConjugateComplexMatrix_entry, star_sub, star_mul]
  simp only [Matrix.transpose_apply, (symplecticOrthogonal_column_pair g j i).2,
    Complex.ofReal_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual compact differential in conjugate complex coordinates is
faithful, and its entries are obtained by differentiating the two real blocks.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem exists_typeC_conjugateComplexLieDifferential
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q)) :
    ∃ D : GroupLieAlgebra I KC →ₗ⁅ℝ⁆ B, Function.Injective D ∧
      ∀ (η : ℝ → KC) (_hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1)
        (i j : ι), HasDerivAt (fun t ↦ Q (η t) i j)
          (D (rootCompactGenerator η h₀) i j) 0 := by
  let : CompleteSpace B := FiniteDimensional.complete ℝ _
  have hq : ContMDiff I 𝓘(ℝ, B) ∞ Q := by
    let F : (ι → ι → ℂ) →L[ℝ] B :=
      (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
    have h : ContMDiff I 𝓘(ℝ, (ι → ι → ℂ)) ∞ (fun g : KC ↦ fun i j ↦ Q g i j) := by
      apply contMDiff_pi_space.mpr
      intro i
      apply contMDiff_pi_space.mpr
      intro j
      simp only [typeCConjugateComplexMatrix_entry]
      let F : ℂ →L[ℝ] ℂ := ((ContinuousLinearMap.lsmul ℂ ℂ) Complex.I).restrictScalars ℝ
      exact (Complex.ofRealCLM.contMDiff.comp (hEntry (.inl i) (.inl j))).sub
        (F.contMDiff.comp (Complex.ofRealCLM.contMDiff.comp (hEntry (.inr i) (.inl j))))
    exact F.contMDiff.comp h
  have hqi : Function.Injective Q := by
    intro g k he
    apply symplecticOrthogonalComplexMatrix_injective
    ext i j
    exact star_injective (congrArg (fun A : B ↦ A i j) he)
  obtain ⟨D, hD, hcurve⟩ := exists_faithfulMatrixLieDifferential Q hq hqi
  refine ⟨D, hD, fun η hs h₀ i j ↦ ?_⟩
  let F : B →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  exact F.hasFDerivAt.comp_hasDerivAt 0 (hcurve η hs h₀)

set_option backward.isDefEq.respectTransparency false in
/-- Differentiating the inverse identity shows that the conjugate complex
compact Lie differential takes values in the skew-Hermitian matrices.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem typeC_conjugateComplexLieDifferential_skewHermitian
    (D : GroupLieAlgebra I KC →ₗ⁅ℝ⁆ B)
    (hcurve : ∀ (η : ℝ → KC) (_hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1)
      (i j : ι), HasDerivAt (fun t ↦ Q (η t) i j) (D (rootCompactGenerator η h₀) i j) 0)
    (X : GroupLieAlgebra I KC) : (D X)ᴴ = -D X := by
  let η (t : ℝ) : KC := lieGroupExp (I := I) (t • X)
  have hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η := contMDiff_lieGroupExp_smul X
  have h₀ : η 0 = 1 := by simp [η, lieGroupExp_zero]
  have hX : rootCompactGenerator η h₀ = X := mfderiv_lieGroupExp_smul_zero X
  ext i j
  have h₁ := hcurve η hs h₀ i j
  have h₂ := hcurve η hs h₀ j i
  rw [hX] at h₁ h₂
  have hneg : HasDerivAt (fun t : ℝ ↦ Q (η (-t)) i j) (-(D X i j)) 0 := by
    have hneg' : HasDerivAt (fun t : ℝ ↦ -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have hd := h₁.scomp_of_eq (x := (0 : ℝ)) hneg' (by simp)
    rw [neg_smul, one_smul] at hd
    exact hd
  have hconj := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h₂
  have he : (fun t : ℝ ↦ Q (η (-t)) i j) = fun t ↦ star (Q (η t) j i) := by
    funext t
    have hinv : η (-t) = (η t)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      change lieGroupExp (I := I) ((-t) • X) * lieGroupExp (I := I) (t • X) = 1
      rw [← lieGroupExp_smul_add, neg_add_cancel, zero_smul, lieGroupExp_zero]
    rw [hinv, typeCConjugateComplexMatrix_inv, Matrix.conjTranspose_apply]
  rw [he] at hneg
  exact hconj.unique hneg

end Langlands.RealCoveringGroups

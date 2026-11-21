import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactLieComplexification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCSphericalPhaseWeights

/-! # The actual compact Lie algebra in type C phase coordinates -/

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup ι)] [T2Space ↥(symplecticOrthogonalSubgroup ι)]

local notation "KC" => symplecticOrthogonalSubgroup ι
local notation "R" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "B" => Matrix ι ι ℂ
local notation "Q" => (typeCConjugateComplexMatrix (ι := ι))
local notation "β" => (typeCCompactCoordinatePhase (ι := ι))

local instance : LieGroup I (minSmoothness ℝ 3) ↥(symplecticOrthogonalSubgroup ι) :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

omit [I.Boundaryless] [T2Space ↥(symplecticOrthogonalSubgroup ι)] in
private theorem conjugateComplexLieDifferential_of_exp
    (D : GroupLieAlgebra I KC →ₗ⁅ℝ⁆ B)
    (hcurve : ∀ (η : ℝ → KC) (_hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1)
      (i j : ι), HasDerivAt (fun t ↦ Q (η t) i j) (D (rootCompactGenerator η h₀) i j) 0)
    (η : ℝ → KC) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1)
    (X : R) (hexp : ∀ t, (η t).val.val = NormedSpace.exp (t • X)) (i j : ι) :
    D (rootCompactGenerator η h₀) i j = (X (.inl i) (.inl j) : ℂ) -
      Complex.I * (X (.inr i) (.inl j) : ℂ) := by
  let M (t : ℝ) : R := NormedSpace.exp (t • X)
  let : CompleteSpace R := FiniteDimensional.complete ℝ _
  have hM := hasDerivAt_exp_smul_const X (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at hM
  have hd (p q : ι ⊕ ι) : HasDerivAt (fun t ↦ ((M t p q : ℝ) : ℂ)) (X p q : ℂ) 0 := by
    let F : R →L[ℝ] ℂ := Complex.ofRealCLM.comp (Matrix.entryLinearMap ℝ ℝ p q).toContinuousLinearMap
    exact F.hasFDerivAt.comp_hasDerivAt 0 hM
  let F : ℂ →L[ℝ] ℂ := ((ContinuousLinearMap.lsmul ℂ ℂ) Complex.I).restrictScalars ℝ
  have h₂ : HasDerivAt (fun t ↦ Complex.I * (M t (.inr i) (.inl j) : ℂ))
      (Complex.I * (X (.inr i) (.inl j) : ℂ)) 0 :=
    F.hasFDerivAt.comp_hasDerivAt 0 (hd (.inr i) (.inl j))
  have h := (hd (.inl i) (.inl j)).sub h₂
  have hη := hcurve η hs h₀ i j
  simp_rw [typeCConjugateComplexMatrix_entry, hexp] at hη
  exact hη.unique h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- With smooth real entries and smooth coordinate long and short difference
curves, the actual complexified compact Lie algebra identifies with matrices
and each imaginary phase tangent corresponds to its diagonal matrix unit.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem exists_typeC_actualCompactLieComplexification
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (α : ∀ i j : ι, i ≠ j → ℝ → KC)
    (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I ∞ (α i j hij))
    (h0α : ∀ i j hij, α i j hij 0 = 1)
    (hα : ∀ i j hij t, (α i j hij t).val =
      symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t)) :
    ∃ e : (ℂ ⊗[ℝ] GroupLieAlgebra I KC) ≃ₗ⁅ℂ⁆ B, ∀ i,
      e (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (β i) (typeCCompactCoordinatePhase_zero i)) =
        Matrix.single i i 1 := by
  obtain ⟨D, hDi, hD⟩ := exists_typeC_conjugateComplexLieDifferential hEntry
  refine exists_complexificationEquiv_of_skewHermitian_matrix_generators D hDi
    (typeC_conjugateComplexLieDifferential_skewHermitian D hD)
    (fun i ↦ rootCompactGenerator (β i) (typeCCompactCoordinatePhase_zero i)) ?_ ?_ ?_
  · intro i
    let X : R := symplecticMatrixRootVector (.inl i) (.inr i) -
      symplecticMatrixRootVector (.inr i) (.inl i)
    have hexp (t : ℝ) : (β i t).val.val = NormedSpace.exp (t • (-X)) := by
      change (symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single i t)) : R) = _
      simpa only [X, neg_neg, smul_neg, neg_smul] using symplecticCoordinateRotation_single_eq_exp i (-t)
    ext p q
    rw [conjugateComplexLieDifferential_of_exp D hD (β i) (hs i)
      (typeCCompactCoordinatePhase_zero i) (-X) hexp, show X = _ from
        symplecticMatrixRootVector_long_difference i]
    simp [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, apply_ite]
  · intro i j hij
    let X : R := symplecticMatrixRootVector (.inl i) (.inl j) -
      symplecticMatrixRootVector (.inl j) (.inl i)
    have hexp (t : ℝ) : (α i j hij t).val.val = NormedSpace.exp (t • X) := by
      rw [hα]
      simpa only [X, symplecticPairEquiv_zero, symplecticPairEquiv_one] using
        symplecticPlaneRotation_eq_exp (symplecticPairEquiv i j hij) t
    refine ⟨rootCompactGenerator (α i j hij) (h0α i j hij), ?_⟩
    ext p q
    rw [conjugateComplexLieDifferential_of_exp D hD _ (hsα i j hij) _ X hexp]
    simp [X, symplecticMatrixRootVector, Matrix.single_apply]
    split_ifs <;> simp
  · intro i j hij
    let e := symplecticPairEquiv i j hij
    let a : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let u := β i (Real.pi / 2)
    have hu : u.val = symplecticBlockInclusion e (symplecticCoordinateRotations (Multiplicative.ofAdd a)) := by
      change symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single i (Real.pi / 2))) = _
      rw [symplecticBlockInclusion_coordinateRotations]
      congr 2
      funext x
      obtain ⟨x, rfl⟩ := e.surjective x
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rcases x with k | k
      · fin_cases k <;> simp [e, a, hij.symm]
      · have hne : e (.inr k) ≠ i := fun h ↦ Sum.inr_ne_inl
          (e.injective (h.trans (symplecticPairEquiv_zero i j hij).symm))
        simp [hne]
    let γ (t : ℝ) : KC := u * α i j hij (-t) * u⁻¹
    have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
      (contMDiff_const.mul ((hsα i j hij).comp contDiff_neg.contMDiff)).mul contMDiff_const
    have hγ0 : γ 0 = 1 := by simp [γ, h0α i j hij]
    let X : R := symplecticMatrixRootVector (.inr i) (.inl j) -
      symplecticMatrixRootVector (.inl j) (.inr i)
    have hexp (t : ℝ) : (γ t).val.val = NormedSpace.exp (t • (-X)) := by
      have hg : (γ t).val = symplecticBlockInclusion e (symplecticPlaneRotationPlus (-t)) := by
        change u.val * (α i j hij (-t)).val * u.val⁻¹ = _
        rw [hu, hα]
        simp only [symplecticPlaneRotationPlus, map_mul, map_inv]
        rfl
      rw [hg]
      simpa only [X, e, symplecticPairEquiv_zero, symplecticPairEquiv_one, smul_neg, neg_smul] using
        symplecticPlaneRotationPlus_eq_exp e (-t)
    refine ⟨rootCompactGenerator γ hγ0, ?_⟩
    ext p q
    rw [conjugateComplexLieDifferential_of_exp D hD γ hγ hγ0 (-X) hexp,
      show X = _ from symplecticMatrixRootVector_sum_difference i j hij]
    simp [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, mul_add]
    split_ifs <;> simp

end Langlands.RealCoveringGroups

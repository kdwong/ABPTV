import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverDifference
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactSymplecticLogarithm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactMatrixDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCSphericalPhaseWeights
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Algebra.Group.Matrix

/-!
Home node: unitary_shimura.metaplectic_determinant_twists.
# The determinant double cover of the compact symplectic group

The pullback of squaring by the determinant consists of pairs $(k,z)$
satisfying $z^2=\det k$. Its second projection and the inverse of that
projection are genuine characters.
-/

noncomputable section

open Matrix RealCoveringGroup
open scoped BigOperators

namespace Langlands.RealCoveringGroups

private def complexSquare : ℂˣ →* ℂˣ := powMonoidHom 2

private theorem complexSquare_isCoveringMap : IsCoveringMap (complexSquare : ℂˣ → ℂˣ) :=
  (Complex.isQuotientCoveringMap_npow 2).isCoveringMap

private def complexSquareDoubleCover : AlgebraicDoubleCover ℂˣ ℂˣ where
  proj := complexSquare
  z := -1
  z_ne_one := by
    intro h
    have hz := congrArg (fun z : ℂˣ ↦ (z : ℂ)) h
    norm_num at hz
  z_mul_z := by simp
  z_central x := mul_comm _ _
  surjective x := by
    let z := (x : ℂ) ^ ((2 : ℂ)⁻¹)
    have hz : z ^ 2 = (x : ℂ) := Complex.cpow_nat_inv_pow _ (by decide)
    have h₀ : z ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hz
      exact x.ne_zero hz.symm
    exact ⟨Units.mk0 z h₀, Units.ext hz⟩
  kernel_iff x := by
    change x ^ 2 = 1 ↔ x = 1 ∨ x = -1
    constructor
    · intro h
      have hx : (x : ℂ) ^ 2 = 1 := by
        exact congrArg (fun z : ℂˣ ↦ (z : ℂ)) h
      have hf : ((x : ℂ) - 1) * ((x : ℂ) + 1) = 0 := by
        linear_combination hx
      rcases mul_eq_zero.mp hf with h | h
      · exact Or.inl (Units.ext (sub_eq_zero.mp h))
      · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left h))
    · rintro (rfl | rfl) <;> simp

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The determinant of the compact matrix group in the complex convention
in which the imaginary compact phase tangents have eigenvalue $+1$. -/
def symplecticCompactDeterminant : ↥(symplecticOrthogonalSubgroup ι) →* ℂˣ :=
  (Matrix.detMonoidHom.comp (typeCConjugateComplexMatrix (ι := ι))).toHomUnits

/-- The fiber product of the compact determinant and the squaring map. -/
abbrev SymplecticCompactDeterminantCover :=
  doubleCoverPullbackSubgroup complexSquareDoubleCover (symplecticCompactDeterminant ι)

/-- The determinant cover as a central double cover of the compact
symplectic group.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
def symplecticCompactDeterminantCover :
    AlgebraicDoubleCover ↥(symplecticOrthogonalSubgroup ι) (SymplecticCompactDeterminantCover ι) :=
  doubleCoverPullback complexSquareDoubleCover (symplecticCompactDeterminant ι)

/-- The determinant half-character on the fiber product and its inverse.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
def symplecticCompactHalfDeterminant (positive : Bool) : SymplecticCompactDeterminantCover ι →* ℂˣ :=
  let χ := doubleCoverPullbackToTotal complexSquareDoubleCover (symplecticCompactDeterminant ι)
  if positive then χ else χ⁻¹

/-- Both half-characters are genuine.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
theorem symplecticCompactHalfDeterminant_kernel (positive : Bool) :
    symplecticCompactHalfDeterminant ι positive (symplecticCompactDeterminantCover ι).z = -1 := by
  cases positive
  · change (-1 : ℂˣ)⁻¹ = -1
    simp
  · rfl

theorem symplecticCompactHalfDeterminant_sq (positive : Bool) (x : SymplecticCompactDeterminantCover ι) :
    symplecticCompactHalfDeterminant ι positive x ^ 2 =
      if positive then symplecticCompactDeterminant ι x.val.1
      else (symplecticCompactDeterminant ι x.val.1)⁻¹ := by
  have hx := x.property
  change symplecticCompactDeterminant ι x.val.1 = x.val.2 ^ 2 at hx
  cases positive <;> simp [symplecticCompactHalfDeterminant, doubleCoverPullbackToTotal, hx, inv_pow]

/-- The determinant fiber product has the topology of a double cover.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
theorem isTopologicalDoubleCover_symplecticCompactDeterminantCover
    [IsTopologicalGroup ↥(symplecticOrthogonalSubgroup ι)] :
    IsTopologicalDoubleCover (symplecticCompactDeterminantCover ι) := by
  apply isTopologicalDoubleCover_doubleCoverPullback
  · exact complexSquare_isCoveringMap
  · apply Units.isOpenEmbedding_val.continuous_iff.mpr
    change Continuous (fun k : symplecticOrthogonalSubgroup ι ↦ (typeCConjugateComplexMatrix k).det)
    have hdet : Continuous (Matrix.det : Matrix ι ι ℂ → ℂ) := continuous_id.matrix_det
    apply hdet.comp
    apply continuous_matrix
    intro i j
    simp only [typeCConjugateComplexMatrix_entry]
    have h : Continuous (fun k : symplecticOrthogonalSubgroup ι ↦ k.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (Complex.continuous_ofReal.comp (h.matrix_elem _ _)).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp (h.matrix_elem _ _)))

/-- The determinant on the coordinate phase group is the exponential of the
sum of the coordinate angles, in the conjugate complex convention. -/
theorem symplecticCompactDeterminant_phases (t : ι → ℝ) :
    (symplecticCompactDeterminant ι (typeCCompactPhases (Multiplicative.ofAdd t)) : ℂ) =
      Complex.exp (-(∑ j, (t j : ℂ)) * Complex.I) := by
  have h : typeCConjugateComplexMatrix (typeCCompactPhases (Multiplicative.ofAdd t)) =
      Matrix.diagonal (fun j ↦ Complex.exp ((-(t j : ℝ) : ℂ) * Complex.I)) := by
    ext i j
    change star (symplecticOrthogonalComplexMatrix
      (typeCCompactPhases (Multiplicative.ofAdd t)) i j) = _
    rw [show symplecticOrthogonalComplexMatrix (typeCCompactPhases (Multiplicative.ofAdd t)) =
      Matrix.diagonal (fun j ↦ (Real.cos (t j) : ℂ) + Complex.I * (Real.sin (t j) : ℂ)) from
      symplecticOrthogonalComplexMatrix_coordinateRotations t]
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, star_add, star_mul, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I]
      rw [show ((-(t i : ℝ) : ℂ) * Complex.I) = (-(t i : ℂ)) * Complex.I by rfl,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
    · simp [hij]
  change (typeCConjugateComplexMatrix (typeCCompactPhases (Multiplicative.ofAdd t))).det = _
  rw [h, Matrix.det_diagonal, ← Complex.exp_sum]
  congr 1
  simp [Finset.sum_mul, Finset.sum_neg_distrib]

/-- The identity-based lift of the real coordinate phase homomorphism to the
determinant cover. Its second coordinate is the exponential of the half-sum. -/
def symplecticCompactDeterminantCoverPhases :
    Multiplicative (ι → ℝ) →* SymplecticCompactDeterminantCover ι where
  toFun t :=
    ⟨(typeCCompactPhases t, Units.mk0
        (Complex.exp (-(∑ j, (t.toAdd j : ℂ)) * Complex.I / 2)) (Complex.exp_ne_zero _)), by
      apply Units.ext
      change (symplecticCompactDeterminant ι (typeCCompactPhases t) : ℂ) =
        (Complex.exp (-(∑ j, (t.toAdd j : ℂ)) * Complex.I / 2)) ^ 2
      rw [show t = Multiplicative.ofAdd t.toAdd from rfl,
        symplecticCompactDeterminant_phases ι]
      let a : ℂ := -(∑ j, (t.toAdd j : ℂ)) * Complex.I
      change Complex.exp a = (Complex.exp (a / 2)) ^ 2
      rw [pow_two, ← Complex.exp_add]
      congr 1
      ring⟩
  map_one' := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_one typeCCompactPhases
    · apply Units.ext
      simp
  map_mul' t u := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_mul typeCCompactPhases t u
    · apply Units.ext
      change Complex.exp (-(∑ j, ((t.toAdd j + u.toAdd j : ℝ) : ℂ)) * Complex.I / 2) =
        Complex.exp (-(∑ j, (t.toAdd j : ℂ)) * Complex.I / 2) *
          Complex.exp (-(∑ j, (u.toAdd j : ℂ)) * Complex.I / 2)
      simp only [Complex.ofReal_add, Finset.sum_add_distrib]
      rw [← Complex.exp_add]
      congr 1
      ring

/-- The two determinant half-characters on the lifted coordinate phase group.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
theorem symplecticCompactHalfDeterminant_phases (positive : Bool) (t : ι → ℝ) :
    (symplecticCompactHalfDeterminant ι positive
        (symplecticCompactDeterminantCoverPhases ι (Multiplicative.ofAdd t)) : ℂ) =
      Complex.exp ((if positive then -1 else 1) * (∑ j, (t j : ℂ)) * Complex.I / 2) := by
  cases positive
  · change (Complex.exp (-(∑ j, (t j : ℂ)) * Complex.I / 2))⁻¹ = _
    rw [← Complex.exp_neg]
    congr 1
    simp [neg_div]
  · change Complex.exp (-(∑ j, (t j : ℂ)) * Complex.I / 2) = _
    simp

/-- The lifted coordinate phases are continuous in the space of angles. -/
theorem continuous_symplecticCompactDeterminantCoverPhases :
    Continuous (fun t : ι → ℝ ↦ symplecticCompactDeterminantCoverPhases ι
      (Multiplicative.ofAdd t)) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact continuous_symplecticCoordinateRotations.subtype_mk _
  · apply Units.isOpenEmbedding_val.continuous_iff.mpr
    change Continuous (fun t : ι → ℝ ↦ Complex.exp (-(∑ j, (t j : ℂ)) * Complex.I / 2))
    fun_prop

/-- A full turn in one phase coordinate lifts to the nonidentity kernel element. -/
theorem symplecticCompactDeterminantCoverPhases_fullTurn (i : ι) :
    symplecticCompactDeterminantCoverPhases ι (Multiplicative.ofAdd (Pi.single i (2 * Real.pi))) =
      (symplecticCompactDeterminantCover ι).z := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact symplecticCoordinateRotation_period i
  · apply Units.ext
    change Complex.exp (-(∑ j, ((Pi.single i (2 * Real.pi) : ι → ℝ) j : ℂ)) *
      Complex.I / 2) = -1
    have hs : (∑ j, ((Pi.single i (2 * Real.pi) : ι → ℝ) j : ℂ)) = (2 * Real.pi : ℝ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    rw [hs, show -((2 * Real.pi : ℝ) : ℂ) * Complex.I / 2 = -((Real.pi : ℂ) * Complex.I)
      by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- In positive rank the determinant pullback is connected. -/
theorem pathConnectedSpace_symplecticCompactDeterminantCover
    [Nonempty ι] [IsTopologicalGroup ↥(symplecticOrthogonalSubgroup ι)] :
    PathConnectedSpace (SymplecticCompactDeterminantCover ι) := by
  let : PathConnectedSpace ↥(symplecticOrthogonalSubgroup ι) :=
    pathConnectedSpace_symplecticOrthogonalSubgroup
  let D := symplecticCompactDeterminantCover ι
  let i : ι := Classical.choice inferInstance
  have h :=
    (PathConnectedSpace.joined (0 : ι → ℝ) (Pi.single i (2 * Real.pi))).map
      (continuous_symplecticCompactDeterminantCoverPhases ι)
  have h₀ : symplecticCompactDeterminantCoverPhases ι (Multiplicative.ofAdd (0 : ι → ℝ)) = 1 :=
    map_one _
  rw [h₀, symplecticCompactDeterminantCoverPhases_fullTurn ι i] at h
  exact DoubleCoverDifference.pathConnectedSpace_of_joined_kernel D
    (isTopologicalDoubleCover_symplecticCompactDeterminantCover ι) h

/-- If a lift of the coordinate phase homomorphism closes after a full turn
in each coordinate, its image has trivial intersection with the covering
kernel. -/
theorem typeC_phaseLift_eq_one_of_fullTurn_eq_one
    {L : Type*} [Group L] (p : L →* ↥(symplecticOrthogonalSubgroup ι))
    (lift : Multiplicative (ι → ℝ) →* L) (hlift : p.comp lift = typeCCompactPhases)
    (hperiod : ∀ i : ι, lift (Multiplicative.ofAdd (Pi.single i (2 * Real.pi))) = 1)
    (t : Multiplicative (ι → ℝ)) (ht : p (lift t) = 1) : lift t = 1 := by
  classical
  have ht' : typeCCompactPhases t = 1 :=
    (DFunLike.congr_fun hlift t).symm.trans ht
  have hmat := symplecticOrthogonalComplexMatrix_coordinateRotations t.toAdd
  change symplecticOrthogonalComplexMatrix (typeCCompactPhases t) = _ at hmat
  rw [ht', map_one] at hmat
  have hθ (i : ι) : Real.cos (t.toAdd i) = 1 := by
    have h := congrArg (fun M : Matrix ι ι ℂ ↦ (M i i).re) hmat
    have h' : (Complex.cos (t.toAdd i : ℂ)).re = 1 := by
      simpa [Complex.mul_re] using h.symm
    rwa [← Complex.ofReal_cos, Complex.ofReal_re] at h'
  choose m hm using fun i ↦ (Real.cos_eq_one_iff (t.toAdd i)).mp (hθ i)
  let H := lift.ker.toAddSubgroup
  have hsingle (i : ι) : (Pi.single i (2 * Real.pi) : ι → ℝ) ∈ H := hperiod i
  have hsum : t.toAdd = ∑ i, m i • (Pi.single i (2 * Real.pi) : ι → ℝ) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simpa [zsmul_eq_mul] using (hm j).symm
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · simp
  change t.toAdd ∈ H
  rw [hsum]
  exact H.sum_mem fun i _ ↦ H.zsmul_mem (hsingle i) (m i)


end Langlands.RealCoveringGroups

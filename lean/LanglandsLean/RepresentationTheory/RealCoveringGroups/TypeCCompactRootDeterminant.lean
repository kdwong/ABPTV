import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCompactDeterminantCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactRootWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCharacterDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationProjectionDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalFinitePullbackDifferential
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Home node: unitary_shimura.metaplectic_determinant_twists.

# Determinant on normalized compact symplectic rotations

The defining complex action on a short root rotation has one phase
and its inverse. On a long root rotation it has a single phase.
The determinant thus detects the long rotation, and the continuous
square-root character has half its infinitesimal exponent.
-/

noncomputable section

set_option quotPrecheck false

open Matrix Module RealCoveringGroup
open scoped BigOperators ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {J : Type} [Fintype J] [DecidableEq J]

local notation "K" => ↥(symplecticOrthogonalSubgroup J)
local notation "β" => (typeCCompactCoordinatePhase (ι := J))
local notation "root" => symplecticMatrixRootVector

private theorem symplecticCompactDeterminant_of_defining_weights
    (γ : ℝ → K) (b : Basis J ℂ (J → ℂ)) (w : J → ℤ)
    (hb : ∀ t i, (symplecticOrthogonalComplexMatrix (γ t)).toLin' (b i) =
      Complex.exp ((w i : ℂ) * Complex.I * (t : ℂ)) • b i) (t : ℝ) :
    (symplecticCompactDeterminant J (γ t) : ℂ) =
      Complex.exp (-((∑ i, w i : ℤ) : ℂ) * Complex.I * (t : ℂ)) := by
  let M := symplecticOrthogonalComplexMatrix (γ t)
  have hM : LinearMap.toMatrix b b M.toLin' =
      Matrix.diagonal (fun i ↦ Complex.exp ((w i : ℂ) * Complex.I * (t : ℂ))) := by
    ext i j
    rw [LinearMap.toMatrix_apply, show M.toLin' (b j) = _ from hb t j]
    simp only [map_smul, Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  have hdet : M.det = Complex.exp (((∑ i, w i : ℤ) : ℂ) * Complex.I * (t : ℂ)) := by
    rw [← LinearMap.det_toLin', ← LinearMap.det_toMatrix b, hM, Matrix.det_diagonal,
      ← Complex.exp_sum]
    congr 1
    simp [Int.cast_sum, Finset.sum_mul]
  change ((starRingEnd ℂ).mapMatrix M).det = _
  rw [← RingHom.map_det, hdet, starRingEnd_apply, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_I]

private theorem symplecticCompactDeterminant_of_difference_plane
    {R : Type*} [Fintype R] [DecidableEq R] (e : Fin 2 ⊕ R ≃ J)
    (γ : ℝ → K)
    (hγ : ∀ t, (γ t).val = symplecticBlockInclusion e (symplecticPlaneRotation t))
    (t : ℝ) : (symplecticCompactDeterminant J (γ t) : ℂ) = 1 := by
  obtain ⟨b, hb⟩ := typeCDifferenceRotation_weights e γ hγ
  let w (i : J) : ℤ := (if i = e (.inl 0) then 1 else 0) - (if i = e (.inl 1) then 1 else 0)
  have hw : ∑ i, w i = 0 := by
    simp [w, Finset.sum_sub_distrib]
  simpa [hw] using symplecticCompactDeterminant_of_defining_weights γ b w hb t

private theorem symplecticCompactDeterminant_of_sum_plane
    {R : Type*} [Fintype R] [DecidableEq R] (e : Fin 2 ⊕ R ≃ J)
    (γ : ℝ → K)
    (hγ : ∀ t, (γ t).val = symplecticBlockInclusion e (symplecticPlaneRotationPlus t))
    (t : ℝ) : (symplecticCompactDeterminant J (γ t) : ℂ) = 1 := by
  obtain ⟨b, hb⟩ := typeCSumRotation_weights e γ hγ
  let w (i : J) : ℤ := (if i = e (.inl 0) then 1 else 0) - (if i = e (.inl 1) then 1 else 0)
  have hw : ∑ i, w i = 0 := by
    simp [w, Finset.sum_sub_distrib]
  simpa [hw] using symplecticCompactDeterminant_of_defining_weights γ b w hb t

private theorem symplecticCompactDeterminant_of_difference_exp
    (i j : J) (hij : i ≠ j) (γ : ℝ → K)
    (hγ : ∀ t, (γ t).val.val =
      NormedSpace.exp (t • (root (.inl i) (.inl j) - root (.inl j) (.inl i)))) (t : ℝ) :
    (symplecticCompactDeterminant J (γ t) : ℂ) = 1 := by
  apply symplecticCompactDeterminant_of_difference_plane (symplecticPairEquiv i j hij) γ _ t
  intro s
  apply Subtype.ext
  rw [hγ s]
  simpa using (symplecticPlaneRotation_eq_exp (symplecticPairEquiv i j hij) s).symm

private theorem symplecticCompactDeterminant_of_sum_exp
    (i j : J) (hij : i ≠ j) (γ : ℝ → K)
    (hγ : ∀ t, (γ t).val.val =
      NormedSpace.exp (t • (root (.inr i) (.inl j) - root (.inl j) (.inr i)))) (t : ℝ) :
    (symplecticCompactDeterminant J (γ t) : ℂ) = 1 := by
  apply symplecticCompactDeterminant_of_sum_plane (symplecticPairEquiv i j hij) γ _ t
  intro s
  apply Subtype.ext
  rw [hγ s]
  simpa using (symplecticPlaneRotationPlus_eq_exp (symplecticPairEquiv i j hij) s).symm

/-- The compact coordinate phase has determinant $\exp(-it)$ in the
conjugate complex convention. -/
theorem symplecticCompactDeterminant_coordinatePhase (i : J) (t : ℝ) :
    (symplecticCompactDeterminant J (β i t) : ℂ) = Complex.exp (-Complex.I * (t : ℂ)) := by
  rw [typeCCompactCoordinatePhase, symplecticCompactDeterminant_phases]
  have ht : (∑ j, ((Pi.single i t : J → ℝ) j : ℂ)) = t := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [ht]
  congr 1
  ring

/-- A standard compact root exponential has determinant exponent zero
for a short root and exponent of absolute value one for a long root. -/
theorem symplecticCompactDeterminant_of_standardRootRotation
    (p q : J ⊕ J) (hpq : p ≠ q) (γ : ℝ → K)
    (hγ : ∀ t, (γ t).val.val = NormedSpace.exp (t • (root p q - root q p))) :
    ∃ a : ℤ, (if p.elim id id = q.elim id id then a = 1 ∨ a = -1 else a = 0) ∧
      ∀ t, (symplecticCompactDeterminant J (γ t) : ℂ) =
        Complex.exp (-(a : ℂ) * Complex.I * (t : ℂ)) := by
  have hrev (t : ℝ) : (γ (-t)).val.val = NormedSpace.exp (t • (root q p - root p q)) := by
    rw [hγ, neg_smul, ← smul_neg, neg_sub]
  rcases p with i | i <;> rcases q with j | j
  · have hij : i ≠ j := fun h ↦ hpq (congrArg Sum.inl h)
    exact ⟨0, by simp [hij], fun t ↦ by
      simpa using symplecticCompactDeterminant_of_difference_exp i j hij γ hγ t⟩
  · by_cases h : i = j
    · subst j
      have he (t : ℝ) : γ t = β i (-t) := by
        apply Subtype.ext
        apply Subtype.ext
        rw [hγ]
        exact (symplecticCoordinateRotation_single_eq_exp i t).symm
      exact ⟨-1, by simp, fun t ↦ by
        rw [he t, symplecticCompactDeterminant_coordinatePhase]
        congr 1
        push_cast
        ring⟩
    · exact ⟨0, by simp [h], fun t ↦ by
        simpa using symplecticCompactDeterminant_of_sum_exp j i (Ne.symm h)
          (fun u ↦ γ (-u)) hrev (-t)⟩
  · by_cases h : i = j
    · subst j
      have he (t : ℝ) : γ t = β i t := by
        apply Subtype.ext
        apply Subtype.ext
        change (γ t).val.val = (symplecticCoordinateRotations
          (Multiplicative.ofAdd (Pi.single i t))).val
        rw [hγ]
        simpa only [neg_neg, neg_smul, ← smul_neg, neg_sub] using
          (symplecticCoordinateRotation_single_eq_exp i (-t)).symm
      exact ⟨1, by simp, fun t ↦ by
        simpa [he t] using symplecticCompactDeterminant_coordinatePhase i t⟩
    · exact ⟨0, by simp [h], fun t ↦ by
        simpa using symplecticCompactDeterminant_of_sum_exp i j h γ hγ t⟩
  · have hij : i ≠ j := fun h ↦ hpq (congrArg Sum.inr h)
    have he (x y : J) : root (.inr x) (.inr y) = -root (.inl y) (.inl x) := by
      ext (k | k) (l | l) <;> simp [symplecticMatrixRootVector]
    refine ⟨0, by simp [hij], fun t ↦ ?_⟩
    have h₁ (u : ℝ) : (γ u).val.val =
        NormedSpace.exp (u • (root (.inl i) (.inl j) - root (.inl j) (.inl i))) := by
      rw [hγ, he i j, he j i, neg_sub_neg]
    simpa using symplecticCompactDeterminant_of_difference_exp i j hij γ h₁ t

/-- The same determinant calculation for any normalized opposite pair.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
theorem symplecticCompactDeterminant_of_normalizedRootRotation
    (p q : J ⊕ J) (hpq : p ≠ q) (γ : ℝ → K) (c : ℝ) (hc : c ≠ 0)
    (hγ : ∀ t, (γ t).val.val =
      NormedSpace.exp (t • (c • root p q - c⁻¹ • root q p))) :
    ∃ a : ℤ, (if p.elim id id = q.elim id id then a = 1 ∨ a = -1 else a = 0) ∧
      ∀ t, (symplecticCompactDeterminant J (γ t) : ℂ) =
        Complex.exp (-(a : ℂ) * Complex.I * (t : ℂ)) := by
  rcases symplecticCompactRoot_coefficient p q hpq γ c hc hγ with rfl | rfl
  · apply symplecticCompactDeterminant_of_standardRootRotation p q hpq γ
    intro t
    simpa only [inv_one, one_smul] using hγ t
  · have h := symplecticCompactDeterminant_of_standardRootRotation q p hpq.symm γ
      (fun t ↦ by simpa only [inv_neg, inv_one, neg_smul, one_smul, neg_sub_neg] using hγ t)
    by_cases hidx : p.elim id id = q.elim id id
    · simpa only [if_pos hidx, if_pos hidx.symm] using h
    · simpa only [if_neg hidx, if_neg (Ne.symm hidx)] using h

private theorem typeC_standardLongRootRotation_eq_phase
    (p q : J ⊕ J) (hpq : p ≠ q) (hidx : p.elim id id = q.elim id id)
    (γ : ℝ → K) (hγ : ∀ t, (γ t).val.val =
      NormedSpace.exp (t • (root p q - root q p))) :
    (∀ t, γ t = β (p.elim id id) t) ∨ ∀ t, γ t = β (p.elim id id) (-t) := by
  rcases p with i | i <;> rcases q with j | j <;> change i = j at hidx <;> subst j
  · exact (hpq rfl).elim
  · right
    intro t
    apply Subtype.ext
    apply Subtype.ext
    rw [hγ]
    exact (symplecticCoordinateRotation_single_eq_exp i t).symm
  · left
    intro t
    apply Subtype.ext
    apply Subtype.ext
    change (γ t).val.val = (symplecticCoordinateRotations
      (Multiplicative.ofAdd (Pi.single i t))).val
    rw [hγ]
    simpa only [neg_neg, neg_smul, ← smul_neg, neg_sub] using
      (symplecticCoordinateRotation_single_eq_exp i (-t)).symm
  · exact (hpq rfl).elim

/-- In compact symplectic matrix coordinates every projected long-root
rotation is a single coordinate phase, with either orientation. -/
theorem typeC_normalizedLongRootRotation_eq_phase
    (p q : J ⊕ J) (hpq : p ≠ q) (hidx : p.elim id id = q.elim id id)
    (γ : ℝ → K) (c : ℝ) (hc : c ≠ 0) (hγ : ∀ t, (γ t).val.val =
      NormedSpace.exp (t • (c • root p q - c⁻¹ • root q p))) :
    (∀ t, γ t = β (p.elim id id) t) ∨ ∀ t, γ t = β (p.elim id id) (-t) := by
  rcases symplecticCompactRoot_coefficient p q hpq γ c hc hγ with rfl | rfl
  · apply typeC_standardLongRootRotation_eq_phase p q hpq hidx γ
    intro t
    simpa only [inv_one, one_smul] using hγ t
  · rw [hidx]
    apply typeC_standardLongRootRotation_eq_phase q p hpq.symm hidx.symm γ
    intro t
    simpa only [inv_neg, inv_one, neg_smul, one_smul, neg_sub_neg] using hγ t


/-- A continuous square root of an exponential curve, based at one, has
half the exponent. -/
theorem continuous_squareRoot_exp_curve
    (f : ℝ → ℂˣ) (hf : Continuous f) (hf₀ : f 0 = 1) (b : ℂ)
    (hsq : ∀ t, (f t : ℂ) ^ 2 = Complex.exp (2 * b * (t : ℂ))) :
    ∀ t, (f t : ℂ) = Complex.exp (b * (t : ℂ)) := by
  let g (t : ℝ) : ℂˣ := Units.mk0 (Complex.exp (b * (t : ℂ))) (Complex.exp_ne_zero _)
  have hg : Continuous g := Units.isOpenEmbedding_val.continuous_iff.mpr
    (by change Continuous (fun t : ℝ ↦ Complex.exp (b * (t : ℂ))); fun_prop)
  have he := (Complex.isQuotientCoveringMap_npow 2).isCoveringMap.eq_of_comp_eq hf hg
    (a := (0 : ℝ)) (funext fun t ↦ Units.ext (by
      change (f t : ℂ) ^ 2 = Complex.exp (b * (t : ℂ)) ^ 2
      rw [hsq, pow_two, ← Complex.exp_add]
      congr 1
      ring)) (by rw [hf₀]; exact Units.ext (by simp [g]))
  exact fun t ↦ congrArg (fun z : ℂˣ ↦ (z : ℂ)) (congrFun he t)

/-- The derivative of a continuous lifted determinant half-character on a
normalized compact rotation. For a short root the derivative is zero. -/
theorem hasDerivAt_halfDeterminant_of_rootRotation
    (f : ℝ → ℂˣ) (hf : Continuous f) (hf₀ : f 0 = 1)
    (γ : ℝ → K) (a : ℤ) (hsign : ∀ t,
      (symplecticCompactDeterminant J (γ t) : ℂ) =
        Complex.exp (-(a : ℂ) * Complex.I * (t : ℂ)))
    (positive : Bool) (hsq : ∀ t,
      (f t : ℂ) ^ 2 =
        if positive then (symplecticCompactDeterminant J (γ t) : ℂ)
        else ((symplecticCompactDeterminant J (γ t) : ℂ))⁻¹) :
    HasDerivAt (fun t ↦ (f t : ℂ))
      (-(if positive then (a : ℂ) else -(a : ℂ)) * Complex.I / 2) 0 := by
  let b := -(if positive then (a : ℂ) else -(a : ℂ)) * Complex.I / 2
  have hs (t : ℝ) : (f t : ℂ) ^ 2 = Complex.exp (2 * b * (t : ℂ)) := by
    rw [hsq, hsign]
    cases positive
    · simp only [Bool.false_eq_true, if_false, ← Complex.exp_neg, b, neg_neg]
      congr 1
      ring
    · simp only [if_true, b]
      congr 1
      ring
  change HasDerivAt (fun t ↦ (f t : ℂ)) b 0
  rw [show (fun t ↦ (f t : ℂ)) = fun t : ℝ ↦ Complex.exp (b * (t : ℂ)) from
    funext (continuous_squareRoot_exp_curve f hf hf₀ b hs)]
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul b).cexp

section Level

variable {E H E' H' U V R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group U] [TopologicalSpace U] [ChartedSpace H U] [LieGroup I ∞ U]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace ↥(symplecticOrthogonalSubgroup J)]
  [ChartedSpace H' ↥(symplecticOrthogonalSubgroup J)]
  [LieGroup I' ∞ ↥(symplecticOrthogonalSubgroup J)]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

private theorem imag_halfDeterminantDerivative (a : ℂ) :
    Complex.I * (-a * Complex.I / 2) = a / 2 := by
  calc
    _ = (-a * (Complex.I * Complex.I)) / 2 := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The level of the twisted pullback tests the projected eigenvalues
after translation by the signed half determinant exponents.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
theorem hasRepresentationLevelAtMost_halfDeterminant_iff
    (p : U →* K) (hp : ContMDiff I I' ∞ p) (hV : Module.Finite ℂ V)
    (τ : Representation ℂ K V) (hτ : IsSmoothFiniteRepresentation (I := I') hV τ)
    (χ : U →* ℂˣ) (hχ : Continuous χ)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV (scalarCharacterTwist χ (τ.comp p)))
    (γ : R → ℝ → U) (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ j)) (h₀ : ∀ j, γ j 0 = 1)
    (a : R → ℤ) (hdet : ∀ j t,
      (symplecticCompactDeterminant J (p (γ j t)) : ℂ) =
        Complex.exp (-(a j : ℂ) * Complex.I * (t : ℂ)))
    (positive : Bool) (hsq : ∀ u, (χ u : ℂ) ^ 2 =
      if positive then (symplecticCompactDeterminant J (p u) : ℂ)
      else ((symplecticCompactDeterminant J (p u) : ℂ))⁻¹)
    (c : ℝ) :
    let Z := fun j ↦ rootCompactGenerator (I := I) (γ j) (h₀ j)
    let X := fun j ↦ rootCompactGenerator (I := I') (p ∘ γ j) (by simp [h₀ j])
    HasRepresentationLevelAtMost hV (scalarCharacterTwist χ (τ.comp p)) hμ Z c ↔
      0 ≤ c ∧ ∀ j z, (imaginaryFiniteRepresentationDifferential hV τ hτ (X j)).HasEigenvalue z →
        ‖z + (if positive then (a j : ℂ) else -(a j : ℂ)) / 2‖ ≤ c := by
  intro Z X
  let hτp := hτ.comp p hp
  let b (j : R) := -(if positive then (a j : ℂ) else -(a j : ℂ)) * Complex.I / 2
  have hD (j : R) :
      imaginaryFiniteRepresentationDifferential hV (τ.comp p) hτp (Z j) =
        imaginaryFiniteRepresentationDifferential hV τ hτ (X j) := by
    apply LinearMap.ext
    intro v
    have he := finiteRepresentationDifferential_comp_hom I' I hV τ hτ p hp (Z j)
    have hX : X j = LieGroups.homLieDifferential (I := I) (J := I') p (Z j) :=
      rootCompactGenerator_comp_monoidHom p hp (γ j) (hγ j) (h₀ j)
    rw [imaginaryFiniteRepresentationDifferential_apply,
      imaginaryFiniteRepresentationDifferential_apply]
    simpa only [finiteRepresentationDifferential_apply, ← hX] using
      congrArg (fun f : Module.End ℂ V ↦ Complex.I • f v) he
  have hh (j : R) : HasDerivAt (fun t ↦ (χ (γ j t) : ℂ)) (b j) 0 :=
    hasDerivAt_halfDeterminant_of_rootRotation (fun t ↦ χ (γ j t))
      (hχ.comp (hγ j).continuous) (by simp [h₀ j]) (p ∘ γ j) (a j) (hdet j)
      positive (fun t ↦ hsq (γ j t))
  have heb (j : R) : Complex.I * b j = (if positive then (a j : ℂ) else -(a j : ℂ)) / 2 :=
    imag_halfDeterminantDerivative _
  have hshift (j : R) (z : ℂ) :
      (imaginaryFiniteRepresentationDifferential hV (scalarCharacterTwist χ (τ.comp p)) hμ
        (Z j)).HasEigenvalue (z + (if positive then (a j : ℂ) else -(a j : ℂ)) / 2) ↔
        (imaginaryFiniteRepresentationDifferential hV τ hτ (X j)).HasEigenvalue z := by
    simpa only [Z, heb, hD] using
      (imaginaryFiniteRepresentationDifferential_scalarCharacterTwist_hasEigenvalue_iff
        χ hV (τ.comp p) hτp hμ (γ j) (hγ j) (h₀ j) (b j) (hh j) z)
  constructor
  · intro h
    exact ⟨h.1, fun j z hz ↦ h.2 j _ ((hshift j z).mpr hz)⟩
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun j z hz ↦ ?_⟩
    let d := (if positive then (a j : ℂ) else -(a j : ℂ)) / 2
    have hz' := (hshift j (z - d)).mp (by simpa only [d, sub_add_cancel] using hz)
    simpa only [d, sub_add_cancel] using h j (z - d) hz'

set_option backward.isDefEq.respectTransparency false in
/-- An integral projected spectrum of a root rotation satisfies the
linear level-two bound whenever its half-determinant translate does. -/
theorem hasRepresentationLevelTwo_of_halfDeterminant_twist
    (p : U →* K) (hp : ContMDiff I I' ∞ p) (hV : Module.Finite ℂ V)
    (τ : Representation ℂ K V) (hτ : IsSmoothFiniteRepresentation (I := I') hV τ)
    (χ : U →* ℂˣ) (hχ : Continuous χ)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV (scalarCharacterTwist χ (τ.comp p)))
    (γ : R → ℝ → U) (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ j)) (h₀ : ∀ j, γ j 0 = 1)
    (hmul : ∀ j s t, γ j (s + t) = γ j s * γ j t)
    (hperiod : ∀ j, p (γ j (2 * Real.pi)) = 1)
    (a : R → ℤ) (ha : ∀ j, a j = 0 ∨ a j = 1 ∨ a j = -1) (hdet : ∀ j t,
      (symplecticCompactDeterminant J (p (γ j t)) : ℂ) =
        Complex.exp (-(a j : ℂ) * Complex.I * (t : ℂ)))
    (positive : Bool) (hsq : ∀ u, (χ u : ℂ) ^ 2 =
      if positive then (symplecticCompactDeterminant J (p u) : ℂ)
      else ((symplecticCompactDeterminant J (p u) : ℂ))⁻¹)
    (h : HasRepresentationLevelAtMost hV (scalarCharacterTwist χ (τ.comp p)) hμ
      (fun j ↦ rootCompactGenerator (I := I) (γ j) (h₀ j)) 2) :
    HasRepresentationLevelAtMost hV τ hτ
      (fun j ↦ rootCompactGenerator (I := I') (p ∘ γ j) (by simp [h₀ j])) 2 := by
  obtain ⟨hc, hs⟩ :=
    (hasRepresentationLevelAtMost_halfDeterminant_iff p hp hV τ hτ χ hχ hμ γ hγ h₀ a
      hdet positive hsq 2).mp h
  refine ⟨hc, fun j z hz ↦ ?_⟩
  have hbound := hs j z hz
  obtain ⟨k, rfl⟩ := two_pi_period_imaginary_eigenvalue hV τ hτ (p ∘ γ j)
    (hp.comp (hγ j)) (by simp [h₀ j]) (fun s t ↦ by simp [Function.comp_apply, hmul]) (hperiod j) z hz
  rcases ha j with ha₀ | ha₁ | haNeg
  · simpa [ha₀] using hbound
  · exact norm_intCast_le_two_of_metaplectic_shift positive k (by cases positive <;> simpa [ha₁] using hbound)
  · exact norm_intCast_le_two_of_metaplectic_shift (!positive) k
      (by cases positive <;> simpa [haNeg] using hbound)

end Level


end Langlands.RealCoveringGroups

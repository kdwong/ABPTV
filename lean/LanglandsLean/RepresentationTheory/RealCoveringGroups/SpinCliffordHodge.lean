import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCoordinateMonomialAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalHodgeOperator
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorConsecutivePlaneProducts

/-! # The volume scalar in the mixed middle exterior multiplicity -/

noncomputable section

open CliffordAlgebra Module Set
open scoped BigOperators

namespace Langlands.RealCoveringGroups

variable {J V : Type*} [Fintype J] [LinearOrder J]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
private local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

variable (s : ℝ)
local notation "Q" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ s)
local notation "Cl" => CliffordAlgebra Q
local notation "Cl₀" => CliffordAlgebra.even Q
local notation "B" => cliffordOrderedBasis Q (Pi.basisFun ℝ J)

/-- The ordered Clifford volume element in even dimension. -/
def spinCliffordVolume (h : Even (Fintype.card J)) : Cl₀ :=
  ⟨B Finset.univ, by
    change B Finset.univ ∈ evenOdd Q 0
    simpa only [Finset.card_univ, h.natCast_zmod_two] using
      cliffordOrderedBasis_graded Q (Pi.basisFun ℝ J) (typeDCliffordCoordinate_ortho s) Finset.univ⟩

local notation "X[" k "]" => Set.powersetCard J k

variable {s} (hs : s ≠ 0) (j : J) (k : ℕ)
  (ρ : CliffordAlgebra.even (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ s)) →ₐ[ℝ]
    Module.End ℂ V)

/-- The coefficient map for an increasing Clifford monomial in degree $k$. -/
def spinExteriorCoordinateMap (I : X[k]) : V ≃ₗ[ℂ] V :=
  cliffordMonomialSpinMap ρ (spinDegreeCorrectionUnit s hs j k) ((-1 : ℝ) ^ k)
    (spinDegreeSign_sq k) (spinDegreeCorrectionUnit_involute s hs j k)
    (spinCoordinateCliffordMonomial s hs I.val)
    (by simpa only [powersetCard.mem_iff.mp I.property] using
      spinCoordinateCliffordMonomial_involute s hs I.val)

/-- Conjugation by an odd degree correction changes the volume character
in even dimension. -/
theorem evenCliffordConjugation_spinCliffordVolume (h : Even (Fintype.card J)) :
    evenCliffordConjugation (spinDegreeCorrectionUnit s hs j k) ((-1 : ℝ) ^ k)
      (spinDegreeSign_sq k) (spinDegreeCorrectionUnit_involute s hs j k) (spinCliffordVolume s h) =
    (-1 : ℝ) ^ k • spinCliffordVolume s h := by
  let w := spinDegreeCorrectionUnit s hs j k
  apply Subtype.ext
  change (↑(w⁻¹) : Cl) * B Finset.univ * (w : Cl) = (-1 : ℝ) ^ k • B Finset.univ
  have hm : B Finset.univ * (w : Cl) = (-1 : ℝ) ^ k • ((w : Cl) * B Finset.univ) := by
    by_cases hk : Even k
    · simp [w, spinDegreeCorrectionUnit, hk, hk.neg_one_pow]
    · have hodd := Nat.not_even_iff_odd.mp hk
      have hw : (w : Cl) = CliffordAlgebra.ι Q (Pi.basisFun ℝ J j) := by
        change (spinDegreeCorrectionUnit s hs j k : Cl) = _
        rw [spinDegreeCorrectionUnit, if_neg hk, spinCoordinateCliffordMonomial_val,
          cliffordOrderedBasis_apply Q (Pi.basisFun ℝ J) (typeDCliffordCoordinate_ortho s)]
        let T : Finset J := {j}
        let f := powersetCard.orderIsoOfFin (powersetCard.ofCard (s := T) rfl)
        have hf (i : Fin T.card) : (f i : J) = j := Finset.mem_singleton.mp (f i).property
        change (List.ofFn (fun i : Fin T.card ↦ CliffordAlgebra.ι Q (Pi.basisFun ℝ J (f i)))).prod = _
        simp only [hf, T, Finset.card_singleton, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
          List.prod_nil, mul_one]
      rw [hw, hodd.neg_one_pow, cliffordOrderedBasis_commute_coordinate s]
      simp [h.neg_one_pow]
  rw [mul_assoc, hm, mul_smul_comm, Units.inv_mul_cancel_left]

set_option backward.isDefEq.respectTransparency false in
/-- The volume character determines the scalar by which the Hodge operator
acts on the subset coordinate maps after complementation. -/
theorem spinExteriorCoordinateMap_hodgeSign (h : 2 * k = Fintype.card J)
    (η : ℂ) (hη : η * η = 1)
    (hΩ : ρ (spinCliffordVolume s (by rw [← h]; exact even_two_mul k)) =
      ((s : ℂ) ^ k * (-Complex.I) ^ k * η) • (1 : Module.End ℂ V))
    (I : X[k]) (x : V) :
    orthogonalHodgeSign (by omega : k + k = Fintype.card J) I • spinExteriorCoordinateMap hs j k ρ I x =
      (typeDExteriorSpinHodgePhase k * η) •
        spinExteriorCoordinateMap hs j k ρ (powersetCard.compl (by omega : k+k = Fintype.card J) I) x := by
  let I' := powersetCard.compl (by omega : k + k = Fintype.card J) I
  let hD : Disjoint I.val I'.val := disjoint_compl_right
  let ε : ℤ := (powersetCard.permOfDisjoint hD).sign
  let Ω := spinCliffordVolume s (by rw [← h]; exact even_two_mul k)
  let a := (-1 : ℝ) ^ k
  let w := spinDegreeCorrectionUnit s hs j k
  let hw := spinDegreeCorrectionUnit_involute s hs j k
  let m (T : X[k]) := spinCoordinateCliffordMonomial s hs T.val
  have hm (T : X[k]) : involute (m T : Cl) = a • (m T : Cl) := by
    simpa only [m, a, powersetCard.mem_iff.mp T.property] using
      spinCoordinateCliffordMonomial_involute s hs T.val
  let U (T : X[k]) : Cl₀ := (evenCliffordRelativeUnit w (m T) a (spinDegreeSign_sq k) hw (hm T)).val
  let d := ((-1 : ℝ) ^ k.choose 2) * s ^ k
  have huniv : (powersetCard.disjUnion hD).val = Finset.univ := by
    ext l
    simp [I']
  have hprod : (m I : Cl) * (m I' : Cl) = (ε : ℝ) • Ω.val := by
    change (spinCoordinateCliffordMonomial s hs I.val : Cl) *
      (spinCoordinateCliffordMonomial s hs I'.val : Cl) = _
    rw [spinCoordinateCliffordMonomial_val, spinCoordinateCliffordMonomial_val,
      cliffordOrderedBasis_mul_of_disjoint Q (Pi.basisFun ℝ J) (typeDCliffordCoordinate_ortho s) I I' hD,
      huniv, Int.cast_smul_eq_zsmul] <;> rfl
  have hsq : (m I : Cl) * (m I : Cl) = d • (1 : Cl) := by
    simpa only [m, d, powersetCard.mem_iff.mp I.property, spinCoordinateCliffordMonomial_val] using
      spinCoordinateWord_sq s I.val
  have he : (ε : ℝ) • (U I * Ω) = d • U I' := by
    apply Subtype.ext
    change (ε : ℝ) • (((↑(w⁻¹) : Cl) * (m I : Cl)) * Ω.val) =
      d • ((↑(w⁻¹) : Cl) * (m I' : Cl))
    calc
      _ = (↑(w⁻¹) : Cl) * ((m I : Cl) * ((ε : ℝ) • Ω.val)) := by
        simp only [mul_smul_comm, mul_assoc]
      _ = _ := by
        rw [← hprod, ← mul_assoc (m I : Cl), hsq, smul_mul_assoc, one_mul, mul_smul_comm]
  let volumeScalar := (s : ℂ) ^ k * (-Complex.I) ^ k * η
  have hVolumeNonzero : volumeScalar ≠ 0 := mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hs)) (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)))
    (fun he ↦ by simp [he] at hη)
  have hε : ((ε : ℂ)) = orthogonalHodgeSign (by omega : k + k = Fintype.card J) I :=
    (orthogonalHodgeSign_eq_permOfDisjoint (by omega) I).symm
  have hd : (d : ℂ) = typeDExteriorSpinHodgePhase k * η * volumeScalar := by
    dsimp only [d, volumeScalar, typeDExteriorSpinHodgePhase]
    push_cast
    rw [show (-1 : ℂ) = -(1 : ℂ) by norm_num]
    calc
      _ = (-1 : ℂ) ^ k.choose 2 * (s : ℂ) ^ k *
          ((Complex.I ^ k * (-Complex.I) ^ k) * (η * η)) := by simp [← mul_pow, Complex.I_mul_I, hη]
      _ = _ := by ring
  have hmatrix := congrArg ρ he
  rw [map_smul, map_mul, hΩ, mul_smul_comm, mul_one, map_smul] at hmatrix
  rw [← algebraMap_smul ℂ (ε : ℝ), ← algebraMap_smul ℂ d] at hmatrix
  change (ε : ℂ) • (volumeScalar • ρ (U I)) = (d : ℂ) • ρ (U I') at hmatrix
  have hscaled : volumeScalar • (orthogonalHodgeSign (by omega : k + k = Fintype.card J) I • ρ (U I)) =
      volumeScalar • ((typeDExteriorSpinHodgePhase k * η) • ρ (U I')) := calc
    _ = (ε : ℂ) • (volumeScalar • ρ (U I)) := by
      rw [← hε]
      exact smul_comm volumeScalar (ε : ℂ) _
    _ = (d : ℂ) • ρ (U I') := hmatrix
    _ = _ := by rw [hd, smul_smul, mul_comm volumeScalar]
  have H := smul_right_injective _ hVolumeNonzero hscaled
  change orthogonalHodgeSign (by omega : k + k = Fintype.card J) I • (ρ (U I)) x =
    (typeDExteriorSpinHodgePhase k * η) • (ρ (U I')) x
  exact LinearMap.congr_fun H x

end Langlands.RealCoveringGroups

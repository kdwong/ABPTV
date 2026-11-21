import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixDeterminantCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedParabolicInducingAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HalfModularCharacter

/-! # Infinitesimal normalization from an absolute determinant -/

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance parabolicNormalizationDeterminantRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
private theorem scalarCharacter_value_lieGroupExp
    {P EP HP : Type*}
    [Group P] [TopologicalSpace P] [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [CompleteSpace EP] [TopologicalSpace HP]
    {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [LieGroup IP ∞ P]
    [BoundarylessManifold IP P] [T2Space P]
    (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ) (X : GroupLieAlgebra IP P) :
    (χ (lieGroupExp (I := IP) X) : ℂ) =
      Complex.exp (scalarCharacterLieDifferential χ hχ X) := by
  rw [lieGroupExp_naturality χ hχ]
  change ((lieGroupExp (G := ℂˣ) (I := 𝓘(ℝ, ℂ))
    (LieGroups.homLieDifferential (I := IP) (J := 𝓘(ℝ, ℂ)) χ X) : ℂˣ) : ℂ) =
      Complex.exp (scalarCharacterLieDifferential χ hχ X)
  rw [units_val_lieGroupExp, Complex.exp_eq_exp_ℂ]
  rfl

private theorem halfModularCharacter_norm_sq
    {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [LocallyCompactSpace P]
    (p : P) :
    ‖(halfModularCharacter p : ℂ)‖ ^ 2 = (Measure.modularCharacter p : ℝ) := by
  rw [halfModularCharacter_coe, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (NNReal.coe_nonneg _)]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- A scalar normalization whose squared absolute value is the absolute
determinant of a smooth matrix representation has twice its real
differential equal to the real part of the trace of that representation.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem two_re_scalarCharacterLieDifferential_eq_matrixTrace
    {P EP HP n : Type*}
    [Group P] [TopologicalSpace P] [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [CompleteSpace EP] [FiniteDimensional ℝ EP] [TopologicalSpace HP]
    {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [LieGroup IP ∞ P]
    [BoundarylessManifold IP P] [T2Space P] [Fintype n] [DecidableEq n]
    (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ)
    (ρ : P →* (Matrix n n ℂ)ˣ) (hρ : ContMDiff IP 𝓘(ℝ, Matrix n n ℂ) ∞ ρ)
    (hχρ : ∀ p, ‖(χ p : ℂ)‖ ^ 2 = ‖(ρ p : Matrix n n ℂ).det‖)
    (X : GroupLieAlgebra IP P) :
    let D := (LieGroups.unitsLieAlgebraEquiv (A := Matrix n n ℂ)).toLieHom.comp
      (LieGroups.homLieHom ρ hρ)
    2 * (scalarCharacterLieDifferential χ hχ X).re = (Matrix.trace (D X)).re := by
  intro D
  have hχexp := scalarCharacter_value_lieGroupExp χ hχ X
  have hρexp : (ρ (lieGroupExp (I := IP) X) : Matrix n n ℂ).det =
      Complex.exp (Matrix.trace (D X)) := by
    have h := matrix_det_lieGroupExp_smul (I := IP) ρ hρ X (1 : ℝ)
    simpa only [D, one_smul, Complex.ofReal_one, one_mul] using h
  have h := hχρ (lieGroupExp (I := IP) X)
  rw [hχexp, hρexp, Complex.norm_exp, Complex.norm_exp] at h
  have hlog := congrArg Real.log h
  simpa only [Real.log_pow, Real.log_exp, Nat.cast_ofNat] using hlog

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- For the actual half-modular character, an absolute determinant formula
for the modular character gives the infinitesimal trace formula.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem two_re_halfModularCharacter_differential_eq_matrixTrace
    {P EP HP n : Type*}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [LocallyCompactSpace P]
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP] [FiniteDimensional ℝ EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [LieGroup IP ∞ P]
    [BoundarylessManifold IP P] [T2Space P] [SecondCountableTopology P]
    [Fintype n] [DecidableEq n]
    (ρ : P →* (Matrix n n ℂ)ˣ) (hρ : ContMDiff IP 𝓘(ℝ, Matrix n n ℂ) ∞ ρ)
    (hmod : ∀ p, (Measure.modularCharacter p : ℝ) = ‖(ρ p : Matrix n n ℂ).det‖)
    (X : GroupLieAlgebra IP P) :
    let D := (LieGroups.unitsLieAlgebraEquiv (A := Matrix n n ℂ)).toLieHom.comp
      (LieGroups.homLieHom ρ hρ)
    2 * (scalarCharacterLieDifferential (halfModularCharacter : P →* ℂˣ)
      (contMDiff_halfModularCharacter (I := IP)) X).re = (Matrix.trace (D X)).re := by
  apply two_re_scalarCharacterLieDifferential_eq_matrixTrace
    (halfModularCharacter : P →* ℂˣ) (contMDiff_halfModularCharacter (I := IP)) ρ hρ _ X
  intro p
  rw [halfModularCharacter_norm_sq, hmod]

set_option backward.isDefEq.respectTransparency false in
/-- The value of the Haar modular character at the exponential of a real
tangent vector determines twice the real part of the differential of the
half-modular character in that direction.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem two_re_halfModularCharacter_differential_eq_of_modular_exp
    {P EP HP : Type*}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [LocallyCompactSpace P]
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP] [FiniteDimensional ℝ EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [LieGroup IP ∞ P]
    [BoundarylessManifold IP P] [T2Space P] [SecondCountableTopology P]
    (X : GroupLieAlgebra IP P) (b : ℝ)
    (hb : (Measure.modularCharacter (lieGroupExp (I := IP) X) : ℝ) = Real.exp b) :
    2 * (scalarCharacterLieDifferential (halfModularCharacter : P →* ℂˣ)
      (contMDiff_halfModularCharacter (I := IP)) X).re = b := by
  have hexp := scalarCharacter_value_lieGroupExp
    (halfModularCharacter : P →* ℂˣ) (contMDiff_halfModularCharacter (I := IP)) X
  have h := halfModularCharacter_norm_sq (lieGroupExp (I := IP) X)
  rw [hexp, Complex.norm_exp, hb] at h
  have hl := congrArg Real.log h
  simpa only [Real.log_pow, Real.log_exp, Nat.cast_ofNat] using hl

end Langlands.RealCoveringGroups

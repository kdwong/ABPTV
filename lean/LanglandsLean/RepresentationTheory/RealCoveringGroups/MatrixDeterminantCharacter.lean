import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixDeterminantDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexOneParameterCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Original determinant characters on exponential curves

The infinitesimal matrix action is the actual homomorphism differential
followed by the actual units Lie algebra equivalence. The determinant
and its logarithmic absolute value retain their usual literal formulas.

`Multiplicative ℝ` writes the additive real character as a group
homomorphism. Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance matrixDetCharacterRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

section AlgebraicCharacter

variable {G n : Type*} [Group G] [Fintype n] [DecidableEq n]

/-- The logarithmic absolute determinant is the original real additive
character `g ↦ log |det ρ(g)|`, written multiplicatively.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
def matrixLogAbsDetHom (ρ : G →* (Matrix n n ℂ)ˣ) : G →* Multiplicative ℝ where
  toFun g := Multiplicative.ofAdd (Real.log ‖((ρ g : Matrix n n ℂ).det)‖)
  map_one' := by
    apply Multiplicative.toAdd.injective
    simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change Real.log ‖((ρ (x * y) : Matrix n n ℂ).det)‖ =
      Real.log ‖((ρ x : Matrix n n ℂ).det)‖ +
        Real.log ‖((ρ y : Matrix n n ℂ).det)‖
    rw [map_mul, Units.val_mul, Matrix.det_mul, norm_mul]
    exact Real.log_mul (norm_ne_zero_iff.mpr (Matrix.GeneralLinearGroup.det_ne_zero (ρ x)))
      (norm_ne_zero_iff.mpr (Matrix.GeneralLinearGroup.det_ne_zero (ρ y)))

end AlgebraicCharacter

variable {E H G n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G] [Fintype n] [DecidableEq n]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Along the original group exponential, the determinant character is
the scalar exponential of the trace of the actual differential.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem matrix_det_lieGroupExp_smul
    (ρ : G →* (Matrix n n ℂ)ˣ)
    (hρ : ContMDiff I 𝓘(ℝ, Matrix n n ℂ) ∞ ρ)
    (X : GroupLieAlgebra I G) (t : ℝ) :
    let D := (LieGroups.unitsLieAlgebraEquiv (A := Matrix n n ℂ)).toLieHom.comp
      (LieGroups.homLieHom ρ hρ)
    (ρ (lieGroupExp (I := I) (t • X)) : Matrix n n ℂ).det =
      Complex.exp ((t : ℂ) * Matrix.trace (D X)) := by
  dsimp only
  let D := (LieGroups.unitsLieAlgebraEquiv (A := Matrix n n ℂ)).toLieHom.comp
    (LieGroups.homLieHom ρ hρ)
  let γ (s : ℝ) : Matrix n n ℂ := (ρ (lieGroupExp (I := I) (s • X)) : Matrix n n ℂ)
  have hγ (s : ℝ) : γ s = NormedSpace.exp (s • D X) := by
    dsimp only [γ]
    rw [lieGroupExp_naturality ρ hρ, units_val_lieGroupExp]
    change NormedSpace.exp (D (s • X)) = _
    rw [map_smul]
  have hγ0 : γ 0 = 1 := by simp only [γ, zero_smul, lieGroupExp_zero, map_one, Units.val_one]
  have hγd : HasDerivAt γ (D X) 0 := by
    have h := hasDerivAt_exp_smul_const (D X) (0 : ℝ)
    have heq : γ = fun s : ℝ ↦ NormedSpace.exp (s • D X) := funext hγ
    rw [heq]
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] using h
  have hdet := hasDerivAt_matrix_det_of_one γ (D X) hγ0 hγd
  have hmul (s u : ℝ) : (γ (s + u)).det = (γ s).det * (γ u).det := by
    simp only [γ, lieGroupExp_smul_add, map_mul, Units.val_mul, Matrix.det_mul]
  exact oneParameter_complex_eq_exp_of_hasDerivAt_zero
    (fun s : ℝ ↦ (γ s).det) (Matrix.trace (D X))
    (by rw [hγ0, Matrix.det_one]) hmul hdet t

set_option backward.isDefEq.respectTransparency false in
/-- The original logarithmic absolute determinant on an original
exponential is the real part of the actual differential trace.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem matrixLogAbsDetHom_lieGroupExp
    (ρ : G →* (Matrix n n ℂ)ˣ)
    (hρ : ContMDiff I 𝓘(ℝ, Matrix n n ℂ) ∞ ρ) (X : GroupLieAlgebra I G) :
    let D := (LieGroups.unitsLieAlgebraEquiv (A := Matrix n n ℂ)).toLieHom.comp
      (LieGroups.homLieHom ρ hρ)
    (matrixLogAbsDetHom ρ (lieGroupExp (I := I) X)).toAdd = (Matrix.trace (D X)).re := by
  dsimp only [matrixLogAbsDetHom]
  have h := matrix_det_lieGroupExp_smul (I := I) (G := G) (n := n) ρ hρ X 1
  simp only [one_smul, Complex.ofReal_one, one_mul] at h
  change Real.log ‖(ρ (lieGroupExp (I := I) X) : Matrix n n ℂ).det‖ = _
  rw [h, Complex.norm_exp, Real.log_exp]

end Langlands.RealCoveringGroups

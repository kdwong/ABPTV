import LanglandsLean.AlgebraicGroups.Tori.CocharacterNegativeExponential
import LanglandsLean.AlgebraicGroups.Tori.CocharacterSmoothRealPoints
import LanglandsLean.AlgebraicGroups.Tori.RealUnitExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneHalfRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2DiagonalDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RepresentationCurveDifferential

/-!
# Diagonal comparison with an original algebraic cocharacter

The home node is `unitary_shimura.rank_one_coroot_comparison`, in
`RepresentationTheory.RealCoveringGroups`. The source is the diagonal
coroot comparison immediately before ABPTV (4.7), p. 711.

For the original real algebraic group, a smooth rank-one homomorphism
and an actual algebraic cocharacter agree on every nonzero real diagonal
parameter when their actual differentials agree on the diagonal generator.
The faithful algebraic representation is constructed internally. Its two
values at minus one are identified by the proved half-rotation and algebraic
cocharacter exponential formulas. Smoothness alone is not used to assert
algebraicity of the rank-one homomorphism.

## Conversion glossary

`points`, `realPointsTopology`, `CocharacterGroup`, `cocharacterRealMap`,
Ma's real SL2, its diagonal matrices, and its tangent Lie isomorphism are
the existing ones. `positiveUnit` abbreviates the usual real exponential
regarded as a nonzero real number. The explicit `@Eq E` annotations use
Mathlib's existing identification of each tangent-space carrier with the
prescribed model vector space; they introduce no alternative tangent object.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false

local instance affineCorootSl2LieGroupMinSmoothness :
    LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) (minSmoothness ℝ 3) (RealCoveringGroup.RealSL 2) :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

private def positiveUnit (t : ℝ) : ℝˣ := Units.mk0 (Real.exp t) (Real.exp_ne_zero t)

private theorem positiveUnit_zero : positiveUnit 0 = 1 := by
  apply Units.ext
  exact Real.exp_zero

private theorem contMDiff_positiveUnit : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ positiveUnit := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  exact Real.contDiff_exp.contMDiff

variable (𝔾 : Scheme) [𝔾.Over (Spec (.of ℝ))]
  [IsAlgebraicGroup 𝔾 (Spec (.of ℝ))]

local instance affineCorootRealPointsTopology : TopologicalSpace (points ℝ 𝔾 ℝ) :=
  realPointsTopology 𝔾
local instance affineCorootRealPointsT2Space : T2Space (points ℝ 𝔾 ℝ) := by
  have : IsAffine 𝔾 := isAffine_of_isAffineHom (𝔾 ↘ Spec (.of ℝ))
  exact realPoints_t2Space 𝔾

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H (points ℝ 𝔾 ℝ)] [LieGroup I ∞ (points ℝ 𝔾 ℝ)]

local instance affineCorootLieGroupMinSmoothness :
    LieGroup I (minSmoothness ℝ 3) (points ℝ 𝔾 ℝ) :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

omit [I.Boundaryless] in
private theorem mfderiv_cocharacter_positiveUnit_zero
    (f : CocharacterGroup (CommRingCat.of ℝ) (Grp.mk (𝔾.asOver (Spec (.of ℝ))))) :
    @Eq E
      (mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ cocharacterRealMap f (positiveUnit t)) 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I (cocharacterRealMap f) (1 : ℝˣ) (1 : ℝ)) :=
  mfderiv_comp_real_exp_unit_zero (I := I) (cocharacterRealMap f)
    (contMDiff_cocharacterRealMap 𝔾 f)

/-- A smooth rank-one map and the original algebraic cocharacter have the same
value at minus one when their actual diagonal differentials agree.

Blueprint: unitary_shimura.rank_one_coroot_comparison
-/
theorem map_neg_one_eq_cocharacter_of_differential
    (f : CocharacterGroup (CommRingCat.of ℝ) (Grp.mk (𝔾.asOver (Spec (.of ℝ)))))
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I (points ℝ 𝔾 ℝ))
    (Φ : RealCoveringGroup.RealSL 2 →* points ℝ 𝔾 ℝ)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      @Eq E (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ 1 X) (φ (sl2TangentLieEquiv X)))
    (hd : @Eq E (mfderiv 𝓘(ℝ, ℝ) I (cocharacterRealMap f) (1 : ℝˣ) (1 : ℝ))
      (φ sl2H)) :
    Φ (-1) = cocharacterRealMap f (-1) := by
  obtain ⟨n, r, hr⟩ := exists_closedImmersion_generalLinear (k := ℝ) 𝔾
  have : IsClosedImmersion r.hom.hom.left := hr
  let M := generalLinearRealPointHom 𝔾 n r
  let R := complexRepresentationOfRealMatrices M
  have hRi : Function.Injective R := injective_complexRepresentationOfRealMatrices M
    (injective_generalLinearRealPointHom 𝔾 n r)
  have hRc : Continuous R := continuous_complexRepresentationOfRealMatrices M
    (continuous_generalLinearRealPointHom 𝔾 n r)
  have hR : ContMDiff I 𝓘(ℝ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) ∞ R :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom R hRc
  let S := complexRepresentationOfRealMatrices (n := n)
    ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℝ) n ℝ).toMonoidHom.comp
      (cocharacterRealMap (f ≫ r)))
  have hS (x : ℝˣ) : S x = R (cocharacterRealMap f x) := by
    apply Units.ext
    change realMatrixComplexContinuousAlgHom n
        (TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ (gmRealPoint x ≫ (f ≫ r).hom.hom)) =
      realMatrixComplexContinuousAlgHom n
        (TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ ((gmRealPoint x ≫ f.hom.hom) ≫ r.hom.hom))
    rw [Category.assoc]
    rfl
  let c : ℝ → points ℝ 𝔾 ℝ := fun t ↦ cocharacterRealMap f (positiveUnit t)
  have hcSmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ c :=
    (contMDiff_cocharacterRealMap 𝔾 f).comp contMDiff_positiveUnit
  have hc0 : c 0 = 1 := by simp only [c, positiveUnit_zero, map_one]
  have hdc : @Eq E (mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ)) (φ sl2H) :=
    (mfderiv_cocharacter_positiveUnit_zero 𝔾 f).trans hd
  have hD := hasDerivAt_smoothRepresentation_curve R hR c hcSmooth hc0
  rw [hdc] at hD
  have hn := (generalLinear_cocharacter_neg_one_eq_exp_deriv n (f ≫ r)).2
  change (S (-1) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) =
    NormedSpace.exp (((Real.pi : ℂ) * Complex.I) • deriv
      (fun t : ℝ ↦ (S (positiveUnit t) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) 0) at hn
  have hcurve : (fun t : ℝ ↦ (S (positiveUnit t) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) =
      fun t : ℝ ↦ (R (c t) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) := by
    funext t
    exact congrArg Units.val (hS (positiveUnit t))
  rw [hS, hcurve, hD.deriv] at hn
  apply hRi
  apply Units.ext
  exact (smoothRepresentation_map_neg_one_eq_exp_pi_I_diagonal R hR φ Φ hΦ hdΦ).trans hn.symm

private theorem positiveUnit_add (s t : ℝ) :
    positiveUnit (s + t) = positiveUnit s * positiveUnit t := by
  apply Units.ext
  exact Real.exp_add s t

private theorem sl2Diagonal_add (s t : ℝ) :
    sl2Diagonal (s + t) = sl2Diagonal s * sl2Diagonal t := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Diagonal, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.diag2_coe', Real.exp_add, mul_comm]

private theorem diag2_neg_unit (x : ℝˣ) :
    Matrix.SpecialLinearGroup.diag2 (((-1 : ℝˣ) * x : ℝˣ) : ℝ) (Units.ne_zero _) =
      (-1 : RealCoveringGroup.RealSL 2) * Matrix.SpecialLinearGroup.diag2 (x : ℝ) x.ne_zero := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.diag2_coe']

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ (points ℝ 𝔾 ℝ)] in
private theorem mfderiv_map_sl2Diagonal
    (Φ : RealCoveringGroup.RealSL 2 →* points ℝ 𝔾 ℝ)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ) :
    @Eq E
      (mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ Φ (sl2Diagonal t)) 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ 1 (sl2TangentLieEquiv.symm sl2H)) := by
  have hgen : @Eq (ℝ × ℝ × ℝ)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) sl2Diagonal 0 (1 : ℝ))
      (sl2TangentLieEquiv.symm sl2H) := by
    apply sl2TangentLieEquiv.injective
    exact sl2TangentLinearEquiv_diagonal_generator.trans
      (sl2TangentLieEquiv.apply_symm_apply _).symm
  have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (I'' := I) (f := sl2Diagonal) (g := Φ) 0
    (hΦ.mdifferentiableAt (by simp)) (contMDiff_sl2Diagonal.mdifferentiableAt (by simp)) (1 : ℝ)
  change @Eq E (mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ Φ (sl2Diagonal t)) 0 (1 : ℝ))
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ (sl2Diagonal 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) sl2Diagonal 0 (1 : ℝ))) at hc
  rw [hgen] at hc
  have hb : @Eq E
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ (sl2Diagonal 0) (sl2TangentLieEquiv.symm sl2H))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ 1 (sl2TangentLieEquiv.symm sl2H)) :=
    congrArg (fun g : RealCoveringGroup.RealSL 2 ↦
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ g (sl2TangentLieEquiv.symm sl2H) : E)) sl2Diagonal_zero
  exact hc.trans hb

/-- A smooth rank-one map agrees with the original algebraic cocharacter on
all nonzero real diagonal parameters when their actual differentials agree
on the diagonal generator. This includes the negative component.

Blueprint: unitary_shimura.rank_one_coroot_comparison
-/
theorem map_diag2_eq_cocharacter_of_differential
    (f : CocharacterGroup (CommRingCat.of ℝ) (Grp.mk (𝔾.asOver (Spec (.of ℝ)))))
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I (points ℝ 𝔾 ℝ))
    (Φ : RealCoveringGroup.RealSL 2 →* points ℝ 𝔾 ℝ)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      @Eq E (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ 1 X) (φ (sl2TangentLieEquiv X)))
    (hd : @Eq E (mfderiv 𝓘(ℝ, ℝ) I (cocharacterRealMap f) (1 : ℝˣ) (1 : ℝ))
      (φ sl2H)) (x : ℝˣ) :
    Φ (Matrix.SpecialLinearGroup.diag2 (x : ℝ) x.ne_zero) = cocharacterRealMap f x := by
  have hcurves : (fun t : ℝ ↦ Φ (sl2Diagonal t)) =
      fun t : ℝ ↦ cocharacterRealMap f (positiveUnit t) := by
    refine smooth_oneParameter_eq_of_mfderiv_eq (hΦ.comp contMDiff_sl2Diagonal)
      ((contMDiff_cocharacterRealMap 𝔾 f).comp contMDiff_positiveUnit) ?_ ?_ ?_ ?_ ?_
    · simp only [sl2Diagonal_zero, map_one]
    · simp only [positiveUnit_zero, map_one]
    · intro s t
      rw [sl2Diagonal_add, map_mul]
    · intro s t
      rw [positiveUnit_add, map_mul]
    · rw [mfderiv_map_sl2Diagonal 𝔾 Φ hΦ, hdΦ, sl2TangentLieEquiv.apply_symm_apply]
      exact ((mfderiv_cocharacter_positiveUnit_zero 𝔾 f).trans hd).symm
  have hpos (y : ℝˣ) (hy : 0 < (y : ℝ)) :
      Φ (Matrix.SpecialLinearGroup.diag2 (y : ℝ) y.ne_zero) = cocharacterRealMap f y := by
    have hu : positiveUnit (Real.log (y : ℝ)) = y := by
      apply Units.ext
      exact Real.exp_log hy
    have hdiag : sl2Diagonal (Real.log (y : ℝ)) =
        Matrix.SpecialLinearGroup.diag2 (y : ℝ) y.ne_zero := by
      simp only [sl2Diagonal, Real.exp_log hy]
    have he := congrFun hcurves (Real.log (y : ℝ))
    rw [hdiag, hu] at he
    exact he
  by_cases hx : 0 < (x : ℝ)
  · exact hpos x hx
  · let y : ℝˣ := (-1) * x
    have hy : 0 < (y : ℝ) := by
      have hxn : (x : ℝ) ≠ 0 := x.ne_zero
      change 0 < (-1 : ℝ) * (x : ℝ)
      simpa only [neg_one_mul] using neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hx) hxn)
    have hxy : x = (-1 : ℝˣ) * y := by
      apply Units.ext
      simp [y]
    have hdiag : Matrix.SpecialLinearGroup.diag2 (x : ℝ) x.ne_zero =
        (-1 : RealCoveringGroup.RealSL 2) * Matrix.SpecialLinearGroup.diag2 (y : ℝ) y.ne_zero := by
      simpa only [← hxy] using diag2_neg_unit y
    rw [hdiag, map_mul, map_neg_one_eq_cocharacter_of_differential 𝔾 f φ Φ hΦ hdΦ hd,
      hpos y hy, ← map_mul, ← hxy]

end Langlands.RealCoveringGroups

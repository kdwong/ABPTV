import LieGroups.LinearLieAlgebra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import LanglandsLean.RepresentationTheory.RealCoveringGroups.UniversalRankOneIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2RepresentationPeriod

/-!
# Rank-one integration into a linear Lie group

The home node is `unitary_shimura.linear_rank_one_integration`, in
`RepresentationTheory.RealCoveringGroups`. This proves the linear
Lie-theoretic integration step used following ABPTV (4.3), p. 710.

The target is the original real Lie group G. Its faithful smooth
representation in the actual units of the complex continuous
endomorphism algebra is explicit given data. The source is Ma's
original `RealSL 2`, with the existing Iwasawa atlas. The proof
constructs the smooth rank-one homomorphism and its full differential;
it assumes neither an integrating homomorphism nor a period.

## Conversion glossary

The actual universal-cover rotation is differentiated through its
actual covering projection. `complexContinuousEndLieEquiv` forgets
continuity on finite-dimensional complex endomorphisms by the existing
algebra equivalence and restricts scalars to the reals. The derivative
of the actual faithful representation uses `LieGroups.homLieHom` and
the proved actual units tangent Lie equivalence. Its preferred tangent
identification is the differential of `Units.val`.

The one-parameter comparison uses the existing Banach-algebra
exponential. The two-pi representation theorem, injectivity of the
actual representation, and the established covering descent theorem
construct the map on real SL2. Uniqueness follows on the original
universal cover and then from surjectivity of its projection.

Constructing the faithful smooth representation from the original
algebraic group, the algebraic coroot comparison, and the required
algebraic derived-Cartan comparisons remain separate obligations of
the full root-rotation theorem.
-/

noncomputable section
open scoped Manifold ContDiff
namespace Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false

section AnalyticAux
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
/-- The derivative of a differentiable one-parameter subgroup in a real normed algebra is left multiplication by its derivative at zero.

Blueprint: unitary_shimura.linear_rank_one_integration
-/
theorem hasDerivAt_oneParameter_algebra (f : ℝ → A) (D : A)
    (hm : ∀ s t : ℝ, f (s + t) = f s * f t)
    (hd : HasDerivAt f D 0) (t : ℝ) : HasDerivAt f (f t * D) t := by
  have ht0 : HasDerivAt (fun s : ℝ => f (t + s)) (f t * D) 0 := by
    convert hd.const_mul (f t) using 1
    funext s
    exact hm t s
  have ht0' : HasDerivAt (fun s : ℝ => f (t + s)) (f t * D) (-t + t) := by
    simpa only [neg_add_cancel] using ht0
  have hs := ht0'.comp_const_add (-t) t
  simpa only [add_neg_cancel_left] using hs

/-- A differentiable one-parameter subgroup in a complete real normed algebra is the actual exponential of its derivative at zero.

Blueprint: unitary_shimura.linear_rank_one_integration
-/
theorem oneParameter_algebra_eq_exp (f : ℝ → A) (D : A)
    (h0 : f 0 = 1) (hm : ∀ s t : ℝ, f (s + t) = f s * f t)
    (hd : HasDerivAt f D 0) (t : ℝ) : f t = NormedSpace.exp (t • D) := by
  have hf (s : ℝ) := hasDerivAt_oneParameter_algebra f D hm hd s
  have hg (s : ℝ) : HasDerivAt (fun u : ℝ => NormedSpace.exp ((-u) • D))
      ((-D) * NormedSpace.exp ((-s) • D)) s := by
    simpa only [smul_neg, neg_smul] using
      (hasDerivAt_exp_smul_const' (-D) s)
  have hp (s : ℝ) : HasDerivAt
      (fun u : ℝ => f u * NormedSpace.exp ((-u) • D)) 0 s := by
    convert (hf s).mul (hg s) using 1
    · rfl
    · simp [mul_assoc]
  have he := is_const_of_deriv_eq_zero (fun s => (hp s).differentiableAt)
    (fun s => (hp s).deriv) t 0
  have hprod : f t * NormedSpace.exp ((-t) • D) = 1 := by
    simpa only [neg_zero, zero_smul, NormedSpace.exp_zero, h0, one_mul] using he
  have hinv : NormedSpace.exp ((-t) • D) * NormedSpace.exp (t • D) = 1 := by
    rw [neg_smul, ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
      ((Commute.refl (t • D)).neg_left)
      ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _),
      neg_add_cancel, NormedSpace.exp_zero]
  calc
    f t = f t * (NormedSpace.exp ((-t) • D) * NormedSpace.exp (t • D)) := by
      rw [hinv, mul_one]
    _ = (f t * NormedSpace.exp ((-t) • D)) * NormedSpace.exp (t • D) :=
      (mul_assoc _ _ _).symm
    _ = NormedSpace.exp (t • D) := by rw [hprod, one_mul]

end AnalyticAux

section UnitsExponential

attribute [local instance] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

set_option backward.isDefEq.respectTransparency false in
/-- The exponential in the unit group is the exponential in the underlying
Banach algebra under the usual identification of the tangent space. -/
theorem units_val_lieGroupExp (v : GroupLieAlgebra 𝓘(ℝ, B) Bˣ) :
    ((lieGroupExp (I := 𝓘(ℝ, B)) v : Bˣ) : B) =
      NormedSpace.exp (LieGroups.unitsLieAlgebraEquiv v) := by
  let J := 𝓘(ℝ, B)
  obtain ⟨c, ⟨hc, hc0, hcm, hcd⟩, _⟩ := exists_unique_smooth_oneParameter (I := J) v
  have h1 := oneParameter_eq_lieGroupExp hc hc0 hcm (1 : ℝ)
  rw [one_smul, hcd] at h1
  rw [← h1]
  let f : ℝ → B := Units.val ∘ c
  have hv : ContMDiff J J ∞ (Units.val : Bˣ → B) := Units.contMDiff_val
  have hf : ContMDiff 𝓘(ℝ, ℝ) J ∞ f := hv.comp hc
  have he := mfderiv_comp_apply_of_eq (0 : ℝ)
    (hv.mdifferentiableAt (x := (1 : Bˣ)) (by simp))
    (hc.mdifferentiableAt (by simp)) hc0 (1 : ℝ)
  change @Eq B (mfderiv 𝓘(ℝ, ℝ) J f 0 (1 : ℝ))
    (mfderiv J J (Units.val : Bˣ → B) (1 : Bˣ) (mfderiv 𝓘(ℝ, ℝ) J c 0 (1 : ℝ))) at he
  rw [hcd] at he
  have hd : @Eq B (mfderiv 𝓘(ℝ, ℝ) J f 0 (1 : ℝ)) (LieGroups.unitsLieAlgebraEquiv v) :=
    he.trans (DFunLike.congr_fun
      (LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val (A := B)) v).symm
  have hfd := (mdifferentiableAt_iff_differentiableAt.mp
    (hf.mdifferentiableAt (x := (0 : ℝ)) (by simp))).hasFDerivAt.hasDerivAt
  rw [← mfderiv_eq_fderiv] at hfd
  have h := oneParameter_algebra_eq_exp f (LieGroups.unitsLieAlgebraEquiv v)
    (by change (c 0 : B) = 1; rw [hc0]; rfl)
    (by intro s t; change (c (s + t) : B) = _; rw [hcm]; rfl)
    (hd ▸ hfd) 1
  rw [one_smul] at h
  exact h

end UnitsExponential

section UniversalRotation

/-- The original universal-cover rotation is smooth for the existing covering atlas.

Blueprint: unitary_shimura.linear_rank_one_integration
-/
theorem contMDiff_sl2UniversalRotation :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ sl2UniversalRotation := by
  apply (contMDiff_into_sl2Cover_iff sl2UniversalCoverProjection
    sl2UniversalProjection_isCoveringMap).mpr
  refine ⟨continuous_sl2UniversalRotation, ?_⟩
  have he : (sl2UniversalCoverProjection : Sl2UniversalCover → RealCoveringGroup.RealSL 2) ∘
      sl2UniversalRotation = sl2Rotation := by
    funext t
    exact sl2UniversalRotation_proj t
  rw [he]
  exact contMDiff_sl2Rotation

/-- The actual universal rotation differential is the existing real matrix compact generator.

Blueprint: unitary_shimura.linear_rank_one_integration
-/
theorem sl2UniversalTangentLieEquiv_rotation_generator :
    sl2UniversalTangentLieEquiv
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) sl2UniversalRotation 0 1) =
      sl2CompactGenerator := by
  have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (I'' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (f := sl2UniversalRotation)
    (g := sl2UniversalCoverProjection) 0
    (contMDiff_sl2UniversalCoverProjection.mdifferentiableAt (by simp))
    (contMDiff_sl2UniversalRotation.mdifferentiableAt (by simp)) 1
  have he : (sl2UniversalCoverProjection : Sl2UniversalCover → RealCoveringGroup.RealSL 2) ∘
      sl2UniversalRotation = sl2Rotation := by
    funext t
    exact sl2UniversalRotation_proj t
  change @Eq (ℝ × ℝ × ℝ)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (sl2UniversalCoverProjection ∘ sl2UniversalRotation) 0 1)
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) sl2UniversalCoverProjection
      (sl2UniversalRotation 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) sl2UniversalRotation 0 1)) at hc
  rw [he, sl2UniversalRotation_zero] at hc
  exact (congrArg sl2TangentLinearEquiv hc).symm.trans
    sl2TangentLinearEquiv_rotation_generator

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G]

local instance universalRotationMinSmoothness :
    LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

/-- The actual differential of the constructed universal rank-one rotation is the prescribed image of the original compact generator.

Blueprint: unitary_shimura.linear_rank_one_integration
-/
theorem mfderiv_universalRankOneRotation
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t => universalRankOneHom φ (sl2UniversalRotation t)) 0 1 =
      φ sl2CompactGenerator := by
  have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (I'' := I) (f := sl2UniversalRotation) (g := universalRankOneHom φ) 0
    ((contMDiff_universalRankOneHom φ).mdifferentiableAt (by simp))
    (contMDiff_sl2UniversalRotation.mdifferentiableAt (by simp)) 1
  change @Eq E
    (mfderiv 𝓘(ℝ, ℝ) I (fun t => universalRankOneHom φ (sl2UniversalRotation t)) 0 1)
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (universalRankOneHom φ) (sl2UniversalRotation 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) sl2UniversalRotation 0 1)) at hc
  rw [sl2UniversalRotation_zero, universalRankOneHom_mfderiv] at hc
  exact hc.trans (congrArg φ sl2UniversalTangentLieEquiv_rotation_generator)

end UniversalRotation

attribute [local instance] LieRing.ofAssociativeRing

local instance linearIntegrationMinSmoothnessLEInfty :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]

local instance linearIntegrationCompleteSpace : CompleteSpace V :=
  FiniteDimensional.complete ℂ V

/-- The existing finite-dimensional complex endomorphism algebra equivalence, with real scalar restriction, preserves the commutator Lie bracket.

Blueprint: unitary_shimura.linear_rank_one_integration
-/
def complexContinuousEndLieEquiv : (V →L[ℂ] V) ≃ₗ⁅ℝ⁆ Module.End ℂ V :=
  ((Module.End.toContinuousLinearMap V : Module.End ℂ V ≃ₐ[ℂ] (V →L[ℂ] V)).symm.restrictScalars ℝ).toLieEquiv

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G]

/-- The actual differential of a given smooth complex representation, followed by the existing units tangent and endomorphism equivalences.

Blueprint: unitary_shimura.linear_rank_one_integration
-/
def smoothRepresentationLieHom (R : G →* (V →L[ℂ] V)ˣ)
    (hR : ContMDiff I 𝓘(ℝ, V →L[ℂ] V) ∞ R) :
    GroupLieAlgebra I G →ₗ⁅ℝ⁆ Module.End ℂ V :=
  complexContinuousEndLieEquiv.toLieHom.comp
    (LieGroups.unitsLieAlgebraEquiv.toLieHom.comp (LieGroups.homLieHom R hR))

/-- The actual represented universal rotation has derivative equal to the image of the compact generator under the actual representation differential.

Blueprint: unitary_shimura.linear_rank_one_integration
-/
theorem hasDerivAt_smoothRepresentation_rotation
    (R : G →* (V →L[ℂ] V)ˣ)
    (hR : ContMDiff I 𝓘(ℝ, V →L[ℂ] V) ∞ R)
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G) :
    HasDerivAt (fun t : ℝ => (R (universalRankOneHom φ (sl2UniversalRotation t)) :
      V →L[ℂ] V))
      (LinearMap.toContinuousLinearMap
        ((smoothRepresentationLieHom R hR).comp φ sl2CompactGenerator)) 0 := by
  let F := universalRankOneHom φ
  let c : ℝ → G := fun t => F (sl2UniversalRotation t)
  have hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c :=
    (contMDiff_universalRankOneHom φ).comp contMDiff_sl2UniversalRotation
  have hv : ContMDiff 𝓘(ℝ, V →L[ℂ] V) 𝓘(ℝ, V →L[ℂ] V) ∞
      (Units.val : (V →L[ℂ] V)ˣ → V →L[ℂ] V) := Units.contMDiff_val
  have hη := hv.comp (hR.comp hc)
  have hd := hη.mdifferentiableAt (x := 0) (by simp)
  have hchain := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I)
    (I'' := 𝓘(ℝ, V →L[ℂ] V)) (f := c) (g := Units.val ∘ R) 0
    ((hv.comp hR).mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)) 1
  have hval := mfderiv_comp_apply (I := I) (I' := 𝓘(ℝ, V →L[ℂ] V))
    (I'' := 𝓘(ℝ, V →L[ℂ] V)) (f := R) (g := Units.val) (1 : G)
    (hv.mdifferentiableAt (by simp)) (hR.mdifferentiableAt (by simp))
    (φ sl2CompactGenerator)
  change @Eq (V →L[ℂ] V)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V →L[ℂ] V) (fun t => (R (c t) : V →L[ℂ] V)) 0 1)
    (mfderiv I 𝓘(ℝ, V →L[ℂ] V) (Units.val ∘ R) (c 0)
      (mfderiv 𝓘(ℝ, ℝ) I c 0 1)) at hchain
  have hc0 : c 0 = 1 := by simp [c, F, sl2UniversalRotation_zero]
  let dval : G → E →L[ℝ] (V →L[ℂ] V) := fun g =>
    mfderiv I 𝓘(ℝ, V →L[ℂ] V) (fun x : G => (R x : V →L[ℂ] V)) g
  have hbase : @Eq (E →L[ℝ] (V →L[ℂ] V))
      (mfderiv I 𝓘(ℝ, V →L[ℂ] V) (Units.val ∘ R) (c 0))
      (mfderiv I 𝓘(ℝ, V →L[ℂ] V) (Units.val ∘ R) 1) :=
    congrArg dval hc0
  have hdc : @Eq E (mfderiv 𝓘(ℝ, ℝ) I c 0 1) (φ sl2CompactGenerator) :=
    mfderiv_universalRankOneRotation φ
  have hchain' := hchain.trans
    (congrArg₂ (fun (A : E →L[ℝ] (V →L[ℂ] V)) (X : E) => A X) hbase hdc)
  change @Eq (V →L[ℂ] V)
    (mfderiv I 𝓘(ℝ, V →L[ℂ] V) (Units.val ∘ R) 1 (φ sl2CompactGenerator))
    (mfderiv 𝓘(ℝ, V →L[ℂ] V) 𝓘(ℝ, V →L[ℂ] V) Units.val (R 1)
      (mfderiv I 𝓘(ℝ, V →L[ℂ] V) R 1 (φ sl2CompactGenerator))) at hval
  let dUnitsVal : (V →L[ℂ] V)ˣ → (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) := fun u =>
    mfderiv 𝓘(ℝ, V →L[ℂ] V) 𝓘(ℝ, V →L[ℂ] V) Units.val u
  have hvbase : @Eq ((V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V))
      (mfderiv 𝓘(ℝ, V →L[ℂ] V) 𝓘(ℝ, V →L[ℂ] V) Units.val (R 1))
      (mfderiv 𝓘(ℝ, V →L[ℂ] V) 𝓘(ℝ, V →L[ℂ] V) Units.val 1) :=
    congrArg dUnitsVal R.map_one
  have hval' := hval.trans
    (congrArg (fun A : (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) =>
      A (mfderiv I 𝓘(ℝ, V →L[ℂ] V) R 1 (φ sl2CompactGenerator))) hvbase)
  have hs := (mdifferentiableAt_iff_differentiableAt.mp hd).hasFDerivAt.hasDerivAt
  rw [← mfderiv_eq_fderiv] at hs
  have hfinal : @Eq (V →L[ℂ] V)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V →L[ℂ] V) (fun t => (R (c t) : V →L[ℂ] V)) 0 1)
      (LinearMap.toContinuousLinearMap
        ((smoothRepresentationLieHom R hR).comp φ sl2CompactGenerator)) := by
    apply (hchain'.trans hval').trans
    exact (DFunLike.congr_fun
      (LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val (A := V →L[ℂ] V))
        (mfderiv I 𝓘(ℝ, V →L[ℂ] V) R 1 (φ sl2CompactGenerator))).symm
  exact hfinal ▸ hs

/-- The actual represented universal rotation equals the existing endomorphism exponential of its actual infinitesimal generator.

Blueprint: unitary_shimura.linear_rank_one_integration
-/
theorem smoothRepresentation_universalRotation_eq_exp
    (R : G →* (V →L[ℂ] V)ˣ)
    (hR : ContMDiff I 𝓘(ℝ, V →L[ℂ] V) ∞ R)
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (t : ℝ) :
    (R (universalRankOneHom φ (sl2UniversalRotation t)) : V →L[ℂ] V) =
      NormedSpace.exp (t • LinearMap.toContinuousLinearMap
        ((smoothRepresentationLieHom R hR).comp φ sl2CompactGenerator)) := by
  apply oneParameter_algebra_eq_exp
    (fun s => (R (universalRankOneHom φ (sl2UniversalRotation s)) : V →L[ℂ] V))
    (LinearMap.toContinuousLinearMap
      ((smoothRepresentationLieHom R hR).comp φ sl2CompactGenerator))
  · simp [sl2UniversalRotation_zero]
  · intro s t
    simp only [sl2UniversalRotation_add, map_mul, Units.val_mul]
  · exact hasDerivAt_smoothRepresentation_rotation R hR φ

/-- A faithful smooth finite-dimensional complex representation forces the constructed universal integration to kill the actual two-pi rotation.

Blueprint: unitary_shimura.linear_rank_one_integration
-/
theorem universalRankOneHom_two_pi_eq_one_of_faithful
    (R : G →* (V →L[ℂ] V)ˣ)
    (hR : ContMDiff I 𝓘(ℝ, V →L[ℂ] V) ∞ R) (hRi : Function.Injective R)
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G) :
    universalRankOneHom φ (sl2UniversalRotation (2 * Real.pi)) = 1 := by
  apply hRi
  rw [map_one]
  apply Units.ext
  change (R (universalRankOneHom φ (sl2UniversalRotation (2 * Real.pi))) : V →L[ℂ] V) = 1
  rw [smoothRepresentation_universalRotation_eq_exp R hR φ]
  let D := LinearMap.toContinuousLinearMap
    ((smoothRepresentationLieHom R hR).comp φ sl2CompactGenerator)
  have hsmul : (2 * Real.pi : ℝ) • D = (2 * Real.pi : ℂ) • D := by
    calc
      (2 * Real.pi : ℝ) • D = ((2 * Real.pi : ℝ) : ℂ) • D :=
        (IsScalarTower.algebraMap_smul ℂ (2 * Real.pi : ℝ) D).symm
      _ = (2 * Real.pi : ℂ) • D := by congr 1; simp
  exact (congrArg NormedSpace.exp hsmul).trans
    (exp_two_pi_sl2_compactGenerator ((smoothRepresentationLieHom R hR).comp φ))

/-- Every prescribed real matrix sl2 Lie homomorphism into a real Lie group with a faithful smooth finite-dimensional complex representation has a unique smooth integration on the original real SL2, with the full actual differential.

Blueprint: unitary_shimura.linear_rank_one_integration
-/
theorem existsUnique_rankOneHom_of_faithful
    (R : G →* (V →L[ℂ] V)ˣ)
    (hR : ContMDiff I 𝓘(ℝ, V →L[ℂ] V) ∞ R) (hRi : Function.Injective R)
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G) :
    ∃! Φ : RealCoveringGroup.RealSL 2 →* G,
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ ∧
      ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ 1 X = φ (sl2TangentLieEquiv X) := by
  obtain ⟨Φ, hΦ, hdesc⟩ := (universalRankOneHom_factors_iff φ).mpr
    (universalRankOneHom_two_pi_eq_one_of_faithful R hR hRi φ)
  refine ⟨Φ, ⟨hΦ, universalRankOneHom_descent_mfderiv φ Φ hΦ hdesc⟩, ?_⟩
  rintro Ψ ⟨hΨ, hdΨ⟩
  have hc : Ψ.comp sl2UniversalCoverProjection = universalRankOneHom φ := by
    apply universalRankOneHom_unique φ (Ψ.comp sl2UniversalCoverProjection)
      (hΨ.comp contMDiff_sl2UniversalCoverProjection)
    intro X
    have he := LieGroups.homLieDifferential_comp sl2UniversalCoverProjection Ψ
      contMDiff_sl2UniversalCoverProjection hΨ
    have hx := congrArg (fun A => A X) he
    change mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (Ψ.comp sl2UniversalCoverProjection) 1 X =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Ψ 1
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
          sl2UniversalCoverProjection 1 X) at hx
    exact hx.trans (hdΨ _)
  apply MonoidHom.ext
  intro g
  obtain ⟨u, rfl⟩ := sl2UniversalProjection_surjective g
  exact (DFunLike.congr_fun hc u).trans (DFunLike.congr_fun hdesc u).symm

end Langlands.RealCoveringGroups

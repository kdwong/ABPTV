import LanglandsLean.AlgebraicGroups.Tori.CocharacterRealPoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothOneParameterSubgroups
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Differential determination of algebraic cocharacters

The original Yoneda group law of the project's existing multiplicative
group scheme makes its actual real-unit evaluation points multiplicative.
Composition with a group-scheme cocharacter gives the original real-point
homomorphism, on the existing over-scheme morphism carrier.

For a supplied Hausdorff boundaryless real Lie structure on that original
target group, two smooth real-point cocharacters with the same actual
differential at one are equal as algebraic cocharacters. The subgroup
law of their positive exponential curves follows from the proved group
law; uniqueness of smooth one-parameter subgroups and algebraic separation
then give equality on the whole multiplicative group scheme.

Mathlib's existing manifold on the real units is used. The target topology
and atlas are supplied; this module does not construct the canonical
smooth structure on real points or prove that algebraic morphisms are
smooth for an arbitrary supplied atlas.

## Knowledge base

The home node is `tori.cocharacter_differential`, in `AlgebraicGroups.Tori`.
This is auxiliary background for ABPTV, Section 4, p. 711, the diagonal
cocharacter identity preceding equation (4.7).
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct

namespace Langlands.Tori

local instance gmDifferentialGrpObj : GrpObj
    (multiplicativeGroup (CommRingCat.of ℝ) : Over (Spec (CommRingCat.of ℝ))) :=
  multiplicativeGroup.instGrpObj (CommRingCat.of ℝ)

local instance gmDifferentialPointGroup : Group
    (specOver ℝ ℝ ⟶ multiplicativeGroup (CommRingCat.of ℝ)) :=
  ((yonedaGrp.obj (𝔾ₘ (CommRingCat.of ℝ))).obj (op (specOver ℝ ℝ))).str

local instance gmDifferentialGammaAlgebra : Algebra ℝ Γ((specOver ℝ ℝ).left, ⊤) :=
  gammaAlgebra (CommRingCat.of ℝ) (specOver ℝ ℝ)

set_option backward.isDefEq.respectTransparency false in
private theorem gm_coordinate_mul
    (p q : specOver ℝ ℝ ⟶ multiplicativeGroup (CommRingCat.of ℝ)) :
    homOverToAlgHom (CommRingCat.of ℝ) (LaurentPolynomial ℝ) (specOver ℝ ℝ) (p * q) =
      HopfConvolution.convAlg
        (homOverToAlgHom (CommRingCat.of ℝ) (LaurentPolynomial ℝ) (specOver ℝ ℝ) p)
        (homOverToAlgHom (CommRingCat.of ℝ) (LaurentPolynomial ℝ) (specOver ℝ ℝ) q) := by
  let e := yonedaGrpObjIsoOfRepresentableBy
    (specObjOver (CommRingCat.of ℝ) (LaurentPolynomial ℝ))
    (pointsPresheaf (CommRingCat.of ℝ) (LaurentPolynomial ℝ))
    (specRepresentability (CommRingCat.of ℝ) (LaurentPolynomial ℝ))
  exact (e.hom.app (op (specOver ℝ ℝ))).hom.map_mul p q

set_option backward.isDefEq.respectTransparency false in
private theorem gm_coordinate_eval (x : ℝˣ) (p : LaurentPolynomial ℝ) :
    (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom
      (homOverToAlgHom (CommRingCat.of ℝ) (LaurentPolynomial ℝ) (specOver ℝ ℝ)
        (gmRealPoint x) p) = LaurentPolynomial.eval₂ (RingHom.id ℝ) x p := by
  change (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom
    ((gmRealPoint x).left.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℝ))).inv p)) = _
  rw [gmRealPoint_appTop_eq_eval]
  congr 1
  exact (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℝ))).commRingCatIsoToRingEquiv.apply_symm_apply p

set_option backward.isDefEq.respectTransparency false in
/-- The actual real points obtained by Laurent evaluation preserve
multiplication for the original represented Hopf group law of the existing Gm.

Blueprint: tori.cocharacter_differential
-/
theorem gmRealPoint_mul (x y : ℝˣ) : gmRealPoint (x * y) = gmRealPoint x * gmRealPoint y := by
  apply (specRepresentability (CommRingCat.of ℝ) (LaurentPolynomial ℝ)).homEquiv.injective
  change homOverToAlgHom _ _ _ _ = homOverToAlgHom _ _ _ _
  rw [gm_coordinate_mul]
  apply AddMonoidAlgebra.algHom_ext
  · intro n
    apply (Scheme.ΓSpecIso (CommRingCat.of ℝ)).commRingCatIsoToRingEquiv.injective
    have hc := (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℝ) (A := ℝ) n).comul_eq_tmul_self
    simp only [HopfConvolution.convAlg, AlgHom.comp_apply,
      Bialgebra.comulAlgHom_apply, hc, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul]
    change (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom
      (homOverToAlgHom _ _ _ (gmRealPoint (x * y)) (AddMonoidAlgebra.single n 1)) =
      (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom
      (homOverToAlgHom _ _ _ (gmRealPoint x) (AddMonoidAlgebra.single n 1) *
        homOverToAlgHom _ _ _ (gmRealPoint y) (AddMonoidAlgebra.single n 1))
    rw [map_mul]
    rw [gm_coordinate_eval]
    change LaurentPolynomial.eval₂ (RingHom.id ℝ) (x * y) (LaurentPolynomial.T n) = _
    rw [LaurentPolynomial.eval₂_T]
    rw [gm_coordinate_eval, gm_coordinate_eval]
    change ((x * y) ^ n : ℝˣ).val = _
    simp [LaurentPolynomial.eval₂_T, mul_zpow]
  · exact Subsingleton.elim _ _

/-- Evaluation at the real unit one is the identity of the original
real-point group of the existing multiplicative group scheme.

Blueprint: tori.cocharacter_differential
-/
theorem gmRealPoint_one : gmRealPoint 1 = 1 := by
  have h := gmRealPoint_mul 1 1
  apply mul_left_cancel (a := gmRealPoint 1)
  simpa using h.symm

/-- The actual real-unit evaluation map, with its proved group
homomorphism laws and the original Yoneda group structure on its target.

Blueprint: tori.cocharacter_differential
-/
def gmRealPointHom : ℝˣ →* (specOver ℝ ℝ ⟶ multiplicativeGroup (CommRingCat.of ℝ)) where
  toFun := gmRealPoint
  map_one' := gmRealPoint_one
  map_mul' := gmRealPoint_mul

set_option backward.isDefEq.respectTransparency false in
/-- The real-point homomorphism of an existing algebraic cocharacter:
compose the actual evaluation point with the given group-scheme morphism
through the existing Yoneda group functor.

Blueprint: tori.cocharacter_differential
-/
def cocharacterRealMap {G : Grp (Over (Spec (CommRingCat.of ℝ)))}
    (f : CocharacterGroup (CommRingCat.of ℝ) G) :
    ℝˣ →* (specOver ℝ ℝ ⟶ G.X) :=
  ((yonedaGrp.map f).app (op (specOver ℝ ℝ))).hom.comp gmRealPointHom

/-- The real-point homomorphism is literally composition of the
original real point with the original cocharacter morphism.

Blueprint: tori.cocharacter_differential
-/
theorem cocharacterRealMap_apply {G : Grp (Over (Spec (CommRingCat.of ℝ)))}
    (f : CocharacterGroup (CommRingCat.of ℝ) G) (x : ℝˣ) :
    cocharacterRealMap f x = gmRealPoint x ≫ f.hom.hom := rfl

private def expUnit (t : ℝ) : ℝˣ := Units.mk0 (Real.exp t) (Real.exp_ne_zero t)

private theorem expUnit_zero : expUnit 0 = 1 := by
  apply Units.ext
  simp [expUnit]

private theorem expUnit_add (s t : ℝ) : expUnit (s + t) = expUnit s * expUnit t := by
  apply Units.ext
  simp [expUnit, Real.exp_add]

private theorem contMDiff_expUnit : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ expUnit := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.exp
  exact Real.contDiff_exp.contMDiff

set_option backward.isDefEq.respectTransparency false in
private theorem hom_eq_on_pos_of_mfderiv_eq
    {K E H : Type*} [Group K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
    [BoundarylessManifold I K] [T2Space K]
    (f g : ℝˣ →* K)
    (hf : ContMDiff 𝓘(ℝ, ℝ) I ∞ f) (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ g)
    (hd : mfderiv 𝓘(ℝ, ℝ) I f (1 : ℝˣ) = mfderiv 𝓘(ℝ, ℝ) I g (1 : ℝˣ)) :
    ∀ x : ℝˣ, 0 < (x : ℝ) → f x = g x := by
  have heq : (fun t : ℝ ↦ f (expUnit t)) =
      (fun t : ℝ ↦ g (expUnit t)) := by
    apply Langlands.RealCoveringGroups.smooth_oneParameter_eq_of_mfderiv_eq
      (hf.comp contMDiff_expUnit) (hg.comp contMDiff_expUnit)
    · simp only [Function.comp_apply, expUnit_zero, map_one]
    · simp only [Function.comp_apply, expUnit_zero, map_one]
    · intro s t
      simp only [Function.comp_apply, expUnit_add, map_mul]
    · intro s t
      simp only [Function.comp_apply, expUnit_add, map_mul]
    · have hcf := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I) (0 : ℝ)
        (hf.mdifferentiableAt (x := expUnit 0) (by simp))
        (contMDiff_expUnit.mdifferentiableAt (x := 0) (by simp))
      have hcg := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I) (0 : ℝ)
        (hg.mdifferentiableAt (x := expUnit 0) (by simp))
        (contMDiff_expUnit.mdifferentiableAt (x := 0) (by simp))
      have hline : mfderiv 𝓘(ℝ, ℝ) I ((f) ∘ expUnit) 0 =
          mfderiv 𝓘(ℝ, ℝ) I ((g) ∘ expUnit) 0 := by
        rw [hcf, hcg, expUnit_zero, hd]
      exact congrArg (fun A ↦ A (1 : ℝ)) hline
  intro x hx
  have ht : expUnit (Real.log (x : ℝ)) = x := by
    apply Units.ext
    exact Real.exp_log hx
  have hxmap := congrFun heq (Real.log (x : ℝ))
  rw [ht] at hxmap
  exact hxmap

section Differential
variable {G : Grp (Over (Spec (CommRingCat.of ℝ)))} [IsAffine G.X.left]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace (specOver ℝ ℝ ⟶ G.X)] [ChartedSpace H (specOver ℝ ℝ ⟶ G.X)]
  [LieGroup I ∞ (specOver ℝ ℝ ⟶ G.X)]
  [BoundarylessManifold I (specOver ℝ ℝ ⟶ G.X)] [T2Space (specOver ℝ ℝ ⟶ G.X)]

set_option backward.isDefEq.respectTransparency false in
/-- Actual algebraic cocharacters with smooth real-point maps into the
specified Hausdorff boundaryless Lie group are equal if their actual
manifold differentials at one agree. The target topology and atlas are
supplied on the original point group, and smoothness is an explicit hypothesis.

Blueprint: tori.cocharacter_differential
-/
theorem cocharacter_ext_of_mfderiv_eq
    {f g : CocharacterGroup (CommRingCat.of ℝ) G}
    (hf : ContMDiff 𝓘(ℝ, ℝ) I ∞ (cocharacterRealMap f))
    (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ (cocharacterRealMap g))
    (hd : mfderiv 𝓘(ℝ, ℝ) I (cocharacterRealMap f) (1 : ℝˣ) =
      mfderiv 𝓘(ℝ, ℝ) I (cocharacterRealMap g) (1 : ℝˣ)) : f = g := by
  apply cocharacter_ext_of_pos
  intro x hx
  have h := hom_eq_on_pos_of_mfderiv_eq (cocharacterRealMap f) (cocharacterRealMap g)
    hf hg hd x hx
  calc
    _ = (cocharacterRealMap f x).left := rfl
    _ = (cocharacterRealMap g x).left := congrArg Over.Hom.left h
    _ = _ := rfl

/-- Equality of the actual real differentials of smooth algebraic
cocharacters implies equality of their values at minus one.

Blueprint: tori.cocharacter_differential
-/
theorem cocharacter_neg_one_eq_of_mfderiv_eq
    {f g : CocharacterGroup (CommRingCat.of ℝ) G}
    (hf : ContMDiff 𝓘(ℝ, ℝ) I ∞ (cocharacterRealMap f))
    (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ (cocharacterRealMap g))
    (hd : mfderiv 𝓘(ℝ, ℝ) I (cocharacterRealMap f) (1 : ℝˣ) =
      mfderiv 𝓘(ℝ, ℝ) I (cocharacterRealMap g) (1 : ℝˣ)) :
    cocharacterRealMap f (-1) = cocharacterRealMap g (-1) := by
  rw [cocharacter_ext_of_mfderiv_eq hf hg hd]

/-- It suffices to compare the actual differentials on the tangent
vector one in Mathlib's original real-unit manifold. This is the
one-dimensional form used for a coroot comparison.

Blueprint: tori.cocharacter_differential
-/
theorem cocharacter_ext_of_mfderiv_apply_eq
    {f g : CocharacterGroup (CommRingCat.of ℝ) G}
    (hf : ContMDiff 𝓘(ℝ, ℝ) I ∞ (cocharacterRealMap f))
    (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ (cocharacterRealMap g))
    (hd : mfderiv 𝓘(ℝ, ℝ) I (cocharacterRealMap f) (1 : ℝˣ) (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) I (cocharacterRealMap g) (1 : ℝˣ) (1 : ℝ)) : f = g := by
  apply cocharacter_ext_of_mfderiv_eq hf hg
  exact ContinuousLinearMap.ext_ring hd

end Differential

end Langlands.Tori

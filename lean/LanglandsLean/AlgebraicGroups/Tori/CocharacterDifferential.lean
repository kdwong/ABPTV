import LanglandsLean.AlgebraicGroups.Tori.CocharacterRealPoints
import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.SmoothOneParameterSubgroups
import LanglandsLean.AlgebraicGroups.Tori.RealUnitExponential

/-!
# Differential determination of algebraic cocharacters

Evaluation defines a homomorphism from the units of a commutative real
algebra to the corresponding points of the multiplicative group scheme.
Over the reals, two smooth cocharacters with the same differential at one
coincide on the positive units by uniqueness of one-parameter subgroups.
Algebraic separation then gives equality on the multiplicative group scheme.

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

attribute [local instance] Langlands.AlgebraicGeometry.multiplicativeGroup.instGrpObj

local instance gmPointGroup {A : Type} [CommRing A] [Algebra ℝ A] : Group
    (specOver ℝ A ⟶ multiplicativeGroup (CommRingCat.of ℝ)) :=
  ((yonedaGrp.obj (𝔾ₘ (CommRingCat.of ℝ))).obj (op (specOver ℝ A))).str

local instance gmGammaAlgebra {A : Type} [CommRing A] [Algebra ℝ A] : Algebra ℝ Γ((specOver ℝ A).left, ⊤) :=
  gammaAlgebra (CommRingCat.of ℝ) (specOver ℝ A)

section

variable {A : Type} [CommRing A] [Algebra ℝ A]
set_option backward.isDefEq.respectTransparency false

private theorem gm_coordinate_mul
    (p q : specOver ℝ A ⟶ multiplicativeGroup (CommRingCat.of ℝ)) :
    homOverToAlgHom (CommRingCat.of ℝ) (LaurentPolynomial ℝ) (specOver ℝ A) (p * q) =
      HopfConvolution.convAlg
        (homOverToAlgHom (CommRingCat.of ℝ) (LaurentPolynomial ℝ) (specOver ℝ A) p)
        (homOverToAlgHom (CommRingCat.of ℝ) (LaurentPolynomial ℝ) (specOver ℝ A) q) := by
  let e := yonedaGrpObjIsoOfRepresentableBy
    (specObjOver (CommRingCat.of ℝ) (LaurentPolynomial ℝ))
    (pointsPresheaf (CommRingCat.of ℝ) (LaurentPolynomial ℝ))
    (specRepresentability (CommRingCat.of ℝ) (LaurentPolynomial ℝ))
  exact (e.hom.app (op (specOver ℝ A))).hom.map_mul p q

private theorem gm_coordinate_eval (x : Aˣ) (p : LaurentPolynomial ℝ) :
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom
      (homOverToAlgHom (CommRingCat.of ℝ) (LaurentPolynomial ℝ) (specOver ℝ A)
        (gmPoint x) p) = LaurentPolynomial.eval₂ (algebraMap ℝ A) x p := by
  change (Scheme.ΓSpecIso (CommRingCat.of A)).hom
    ((gmPoint x).left.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℝ))).inv p)) = _
  rw [gmPoint_appTop_eq_eval]
  congr 1
  exact (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℝ))).commRingCatIsoToRingEquiv.apply_symm_apply p

/-- Evaluation preserves multiplication for the represented Hopf group law.

Blueprint: tori.cocharacter_differential
-/
theorem gmPoint_mul (x y : Aˣ) :
    gmPoint (x * y) = gmPoint x * gmPoint y := by
  apply (specRepresentability (CommRingCat.of ℝ) (LaurentPolynomial ℝ)).homEquiv.injective
  change homOverToAlgHom _ _ _ _ = homOverToAlgHom _ _ _ _
  rw [gm_coordinate_mul]
  apply AddMonoidAlgebra.algHom_ext
  · intro n
    apply (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.injective
    have hc := (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℝ) (A := ℝ) n).comul_eq_tmul_self
    simp only [HopfConvolution.convAlg, AlgHom.comp_apply,
      Bialgebra.comulAlgHom_apply, hc, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul]
    change (Scheme.ΓSpecIso (CommRingCat.of A)).hom
      (homOverToAlgHom _ _ _ (gmPoint (x * y)) (AddMonoidAlgebra.single n 1)) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom
      (homOverToAlgHom _ _ _ (gmPoint x) (AddMonoidAlgebra.single n 1) *
        homOverToAlgHom _ _ _ (gmPoint y) (AddMonoidAlgebra.single n 1))
    rw [map_mul, gm_coordinate_eval]
    change LaurentPolynomial.eval₂ (algebraMap ℝ A) (x * y) (LaurentPolynomial.T n) = _
    rw [LaurentPolynomial.eval₂_T, gm_coordinate_eval, gm_coordinate_eval]
    simp [LaurentPolynomial.eval₂_T, mul_zpow]
  · exact Subsingleton.elim _ _

/-- The point defined by the unit element is the group identity.

Blueprint: tori.cocharacter_differential
-/
theorem gmPoint_one : gmPoint (1 : Aˣ) = 1 := by
  have h := gmPoint_mul (1 : Aˣ) 1
  apply mul_left_cancel (a := gmPoint (1 : Aˣ))
  simpa using h.symm

/-- The unit group of a commutative real algebra maps to the corresponding points. -/
def gmPointHom : Aˣ →*
    (specOver ℝ A ⟶ multiplicativeGroup (CommRingCat.of ℝ)) where
  toFun := gmPoint
  map_one' := gmPoint_one
  map_mul' := gmPoint_mul

end

/-- Evaluation on real units as a group homomorphism.

Blueprint: tori.cocharacter_differential
-/
abbrev gmRealPointHom := gmPointHom (A := ℝ)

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
  have heq : (fun t : ℝ ↦ f (positiveUnit t)) =
      (fun t : ℝ ↦ g (positiveUnit t)) := by
    apply Langlands.RealCoveringGroups.smooth_oneParameter_eq_of_mfderiv_eq
      (hf.comp contMDiff_positiveUnit) (hg.comp contMDiff_positiveUnit)
    · simp only [Function.comp_apply, positiveUnit_zero, map_one]
    · simp only [Function.comp_apply, positiveUnit_zero, map_one]
    · intro s t
      simp only [Function.comp_apply, positiveUnit_add, map_mul]
    · intro s t
      simp only [Function.comp_apply, positiveUnit_add, map_mul]
    · exact (mfderiv_comp_real_exp_unit_zero f hf).trans
        ((congrArg (fun A ↦ A (1 : ℝ)) hd).trans (mfderiv_comp_real_exp_unit_zero g hg).symm)
  intro x hx
  have ht : positiveUnit (Real.log (x : ℝ)) = x := by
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

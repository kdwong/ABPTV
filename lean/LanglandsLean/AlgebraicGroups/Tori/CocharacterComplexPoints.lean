import LanglandsLean.AlgebraicGroups.Tori.CocharacterDifferential
import LanglandsLean.AlgebraicGeometry.RealPointsLinearRepresentation

/-!
# Complex-valued points of the original algebraic cocharacter

The home node is `tori.cocharacter_neg_one_exponential`, in
`AlgebraicGroups.Tori`. The source is the algebraic ingredient of the
coroot comparison and its value at minus one in ABPTV (4.7), p. 711.

The same Laurent polynomials give the real and complex matrix entries.
Both evaluations are specializations of the homomorphism on units of a
commutative real algebra.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Tori

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Langlands.AlgebraicGeometry.multiplicativeGroup.instGrpObj

attribute [local instance] gmPointGroup gmGammaAlgebra

private theorem generalLinear_point_coordinate_global {A : Type} [CommRing A] [Algebra ℝ A]
    (n : ℕ)
    (p : specOver ℝ A ⟶ (TauCeti.GeneralLinear.groupScheme ℝ n).X)
    (q : TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n) :
    ((TauCeti.GeneralLinear.groupSchemePointMulEquiv n A).symm p).ofConv q =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom
        (p.left.appTop
          ((eqToHom (TauCeti.GeneralLinear.groupScheme_X_left ℝ n)).appTop
            ((Scheme.ΓSpecIso
              (CommRingCat.of (TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n))).inv q))) := by
  let e := TauCeti.GeneralLinear.groupSchemePointMulEquiv (R := ℝ) n A
  have hl := TauCeti.GeneralLinear.groupSchemePointMulEquiv_apply_left
    (R := ℝ) n A (e.symm p)
  rw [e.apply_symm_apply] at hl
  have hp : p.left ≫ eqToHom (TauCeti.GeneralLinear.groupScheme_X_left ℝ n) =
      Spec.map (CommRingCat.ofHom (e.symm p).ofConv) := by
    rw [hl, Category.assoc]
    simp only [eqToHom_refl, Category.comp_id]
  calc
    _ = (Scheme.ΓSpecIso (CommRingCat.of A)).hom
        ((Spec.map (CommRingCat.ofHom (e.symm p).ofConv)).appTop
          ((Scheme.ΓSpecIso
            (CommRingCat.of (TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n))).inv q)) := by
      symm
      change (((Spec.map (CommRingCat.ofHom (e.symm p).ofConv)).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of A)).hom)
        ((Scheme.ΓSpecIso
          (CommRingCat.of (TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n))).inv q)) = _
      rw [Scheme.ΓSpecIso_naturality]
      simp [e]
    _ = _ := by rw [← hp, Scheme.Hom.comp_appTop]; rfl

private def complexCocharacterMatrixHom (n : ℕ)
    (f : CocharacterGroup (CommRingCat.of ℝ) (TauCeti.GeneralLinear.groupScheme ℝ n)) :
    ℂˣ →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  (TauCeti.GeneralLinear.schemePointsMulEquiv n ℂ).toMonoidHom.comp
    ((((yonedaGrp.map f).app (op (specOver ℝ ℂ))).hom).comp (gmPointHom (A := ℂ)))

/-- The original algebraic cocharacter constructs a complex matrix homomorphism and a common
Laurent coordinate family for its original real and complex points.

Blueprint: tori.cocharacter_neg_one_exponential
-/
theorem exists_complex_generalLinear_cocharacter_points (n : ℕ)
    (f : CocharacterGroup (CommRingCat.of ℝ) (TauCeti.GeneralLinear.groupScheme ℝ n)) :
    ∃ L : ℂˣ →* Matrix.GeneralLinearGroup (Fin n) ℂ,
      ∃ p : Matrix (Fin n) (Fin n) (LaurentPolynomial ℝ),
        (∀ (z : ℂˣ) (i j : Fin n), L z i j =
          LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) z (p i j)) ∧
        (∀ (x : ℝˣ) (i j : Fin n),
          TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ (cocharacterRealMap f x) i j =
            LaurentPolynomial.eval₂ (RingHom.id ℝ) x (p i j)) := by
  let q (i j : Fin n) : TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n :=
    TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv ℝ n
      (TauCeti.GeneralLinear.coordinateRingMap ℝ n (MvPolynomial.X (i, j)))
  let g (i j : Fin n) :=
    (eqToHom (TauCeti.GeneralLinear.groupScheme_X_left ℝ n)).appTop
      ((Scheme.ΓSpecIso
        (CommRingCat.of (TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n))).inv (q i j))
  let p : Matrix (Fin n) (Fin n) (LaurentPolynomial ℝ) := fun i j ↦
    (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℝ))).hom
      (f.hom.hom.left.appTop (g i j))
  refine ⟨complexCocharacterMatrixHom n f, p, ?_, ?_⟩
  · intro z i j
    change TauCeti.GeneralLinear.schemePointsMulEquiv n ℂ
      (gmPoint z ≫ f.hom.hom) i j = _
    rw [TauCeti.GeneralLinear.schemePointsMulEquiv_apply,
      generalLinear_point_coordinate_global]
    change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((gmPoint z ≫ f.hom.hom).left.appTop (g i j)) = _
    rw [Over.comp_left, Scheme.Hom.comp_appTop]
    exact gmPoint_appTop_eq_eval z (f.hom.hom.left.appTop (g i j))
  · intro x i j
    rw [TauCeti.GeneralLinear.schemePointsMulEquiv_apply,
      generalLinear_point_coordinate_global]
    change (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom
      ((gmRealPoint x ≫ f.hom.hom).left.appTop (g i j)) = _
    rw [Over.comp_left, Scheme.Hom.comp_appTop]
    exact gmPoint_appTop_eq_eval x (f.hom.hom.left.appTop (g i j))

end Langlands.Tori

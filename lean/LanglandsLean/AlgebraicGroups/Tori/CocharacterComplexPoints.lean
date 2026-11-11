import LanglandsLean.AlgebraicGroups.Tori.CocharacterDifferential
import LanglandsLean.AlgebraicGeometry.RealPointsLinearRepresentation

/-!
# Complex-valued points of the original algebraic cocharacter

The home node is `tori.cocharacter_neg_one_exponential`, in
`AlgebraicGroups.Tori`. The source is the algebraic ingredient of the
coroot comparison and its value at minus one in ABPTV (4.7), p. 711.

For an actual cocharacter into the existing general linear group scheme,
construct its homomorphism on the original complex-valued points. The
same Laurent regular functions give its real and complex matrix entries.
No complex homomorphism or coordinate family is an input.

## Conversion glossary

The proof-local complex evaluation point is the literal spectrum morphism
of Laurent evaluation, extending the existing real evaluation point. The
multiplicative group and its original Yoneda group law are unchanged.
The general-linear points equivalence and the global-section isomorphisms
are the existing ones. The auxiliary value algebra has the fixed universe
required by the existing spectrum over the real base. No universe shim,
replacement group, or alternative cocharacter definition is introduced.
The proof-local evaluation maps are deliberately private and unmarked.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Tori

set_option backward.isDefEq.respectTransparency false

local instance gmComplexGrpObj : GrpObj
    (multiplicativeGroup (CommRingCat.of ℝ) : Over (Spec (CommRingCat.of ℝ))) :=
  multiplicativeGroup.instGrpObj (CommRingCat.of ℝ)

local instance gmComplexPointGroup : Group
    (specOver ℝ ℂ ⟶ multiplicativeGroup (CommRingCat.of ℝ)) :=
  ((yonedaGrp.obj (𝔾ₘ (CommRingCat.of ℝ))).obj (op (specOver ℝ ℂ))).str

local instance gmComplexGammaAlgebra : Algebra ℝ Γ((specOver ℝ ℂ).left, ⊤) :=
  gammaAlgebra (CommRingCat.of ℝ) (specOver ℝ ℂ)

private def gmComplexPoint (z : ℂˣ) : specOver ℝ ℂ ⟶ multiplicativeGroup (CommRingCat.of ℝ) := by
  refine Over.homMk (Spec.map (CommRingCat.ofHom
    (LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) z))) ?_
  change Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) z)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℝ (LaurentPolynomial ℝ))) =
    Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext r
  exact LaurentPolynomial.eval₂_C _ _ r

private theorem gmComplexPoint_appTop (z : ℂˣ) (p : LaurentPolynomial ℝ) :
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((gmComplexPoint z).left.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℝ))).inv p)) =
      LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) z p := by
  change (((Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) z))).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom)
      ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℝ))).inv p)) = _
  rw [Scheme.ΓSpecIso_naturality]
  simp

private theorem gmComplex_coordinate_mul
    (p q : specOver ℝ ℂ ⟶ multiplicativeGroup (CommRingCat.of ℝ)) :
    homOverToAlgHom (CommRingCat.of ℝ) (LaurentPolynomial ℝ) (specOver ℝ ℂ) (p * q) =
      HopfConvolution.convAlg
        (homOverToAlgHom (CommRingCat.of ℝ) (LaurentPolynomial ℝ) (specOver ℝ ℂ) p)
        (homOverToAlgHom (CommRingCat.of ℝ) (LaurentPolynomial ℝ) (specOver ℝ ℂ) q) := by
  let e := yonedaGrpObjIsoOfRepresentableBy
    (specObjOver (CommRingCat.of ℝ) (LaurentPolynomial ℝ))
    (pointsPresheaf (CommRingCat.of ℝ) (LaurentPolynomial ℝ))
    (specRepresentability (CommRingCat.of ℝ) (LaurentPolynomial ℝ))
  exact (e.hom.app (op (specOver ℝ ℂ))).hom.map_mul p q

private theorem gmComplex_coordinate_eval (z : ℂˣ) (p : LaurentPolynomial ℝ) :
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      (homOverToAlgHom (CommRingCat.of ℝ) (LaurentPolynomial ℝ) (specOver ℝ ℂ)
        (gmComplexPoint z) p) = LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) z p := by
  change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
    ((gmComplexPoint z).left.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℝ))).inv p)) = _
  exact gmComplexPoint_appTop z p

private theorem gmComplexPoint_mul (x y : ℂˣ) :
    gmComplexPoint (x * y) = gmComplexPoint x * gmComplexPoint y := by
  apply (specRepresentability (CommRingCat.of ℝ) (LaurentPolynomial ℝ)).homEquiv.injective
  change homOverToAlgHom _ _ _ _ = homOverToAlgHom _ _ _ _
  rw [gmComplex_coordinate_mul]
  apply AddMonoidAlgebra.algHom_ext
  · intro n
    apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.injective
    have hc := (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℝ) (A := ℝ) n).comul_eq_tmul_self
    simp only [HopfConvolution.convAlg, AlgHom.comp_apply,
      Bialgebra.comulAlgHom_apply, hc, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul]
    change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      (homOverToAlgHom _ _ _ (gmComplexPoint (x * y)) (AddMonoidAlgebra.single n 1)) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      (homOverToAlgHom _ _ _ (gmComplexPoint x) (AddMonoidAlgebra.single n 1) *
        homOverToAlgHom _ _ _ (gmComplexPoint y) (AddMonoidAlgebra.single n 1))
    rw [map_mul, gmComplex_coordinate_eval]
    change LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) (x * y) (LaurentPolynomial.T n) = _
    rw [LaurentPolynomial.eval₂_T, gmComplex_coordinate_eval, gmComplex_coordinate_eval]
    change ((x * y) ^ n : ℂˣ).val = _
    simp [LaurentPolynomial.eval₂_T, mul_zpow]
  · exact Subsingleton.elim _ _

private theorem gmComplexPoint_one : gmComplexPoint 1 = 1 := by
  have h := gmComplexPoint_mul 1 1
  apply mul_left_cancel (a := gmComplexPoint 1)
  simpa using h.symm

private def gmComplexPointHom : ℂˣ →*
    (specOver ℝ ℂ ⟶ multiplicativeGroup (CommRingCat.of ℝ)) where
  toFun := gmComplexPoint
  map_one' := gmComplexPoint_one
  map_mul' := gmComplexPoint_mul

private theorem gmComplexPoint_appTop_eq_eval (z : ℂˣ)
    (p : Γ(Gm (CommRingCat.of ℝ), ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((gmComplexPoint z).left.appTop p) =
      LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) z
        ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℝ))).hom p) := by
  have hi : (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℝ))).inv
      ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℝ))).hom p) = p :=
    (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℝ))).commRingCatIsoToRingEquiv.symm_apply_apply p
  simpa only [hi] using gmComplexPoint_appTop z
    ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℝ))).hom p)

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
    ((((yonedaGrp.map f).app (op (specOver ℝ ℂ))).hom).comp gmComplexPointHom)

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
      (gmComplexPoint z ≫ f.hom.hom) i j = _
    rw [TauCeti.GeneralLinear.schemePointsMulEquiv_apply,
      generalLinear_point_coordinate_global]
    change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((gmComplexPoint z ≫ f.hom.hom).left.appTop (g i j)) = _
    rw [Over.comp_left, Scheme.Hom.comp_appTop]
    exact gmComplexPoint_appTop_eq_eval z (f.hom.hom.left.appTop (g i j))
  · intro x i j
    rw [TauCeti.GeneralLinear.schemePointsMulEquiv_apply,
      generalLinear_point_coordinate_global]
    change (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom
      ((gmRealPoint x ≫ f.hom.hom).left.appTop (g i j)) = _
    rw [Over.comp_left, Scheme.Hom.comp_appTop]
    exact gmRealPoint_appTop_eq_eval x (f.hom.hom.left.appTop (g i j))

end Langlands.Tori

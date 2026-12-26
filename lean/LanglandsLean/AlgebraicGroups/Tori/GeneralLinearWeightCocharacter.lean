import LanglandsLean.AlgebraicGroups.Tori.CocharacterDifferential
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Algebraic cocharacters from integral weights

The home node is `tori.general_linear_weight_cocharacter`, in
`AlgebraicGroups.Tori`. This is the standard algebraic construction used
for the diagonal coroot comparison before ABPTV (4.7), p. 711; it has
no separate theorem number there.

Given an ordinary real basis and integral weights, construct a morphism
from the original multiplicative group scheme to the existing general
linear group scheme. Its natural action on scheme-valued points is the
conjugated diagonal weight action. Group-valued Yoneda constructs the
actual algebraic group homomorphism. Its real-point formula includes
negative units, and its positive exponential derivative is computed on
the original basis. The empty basis is included.

## Conversion glossary

`CocharacterGroup`, `multiplicativeGroup`, the original Langlands points
presheaf and TauCeti's determinant-localization general linear group are
retained. `WithConv` is Mathlib's existing convolution notation; the
proof-local multiplicative equivalence identifies it with the original
Langlands convolution on the same algebra homomorphisms. The relative
Gamma-Spec comparison is the existing equivalence, with the same global
sections and scalar structure. Matrix units, ordinary bases and the
existing matrix-to-linear-group equivalence provide the change of basis.
The comparisons with global sections also apply to the algebraic
weight-filtration stabilizer.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite Matrix
open Langlands.AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Tori

set_option backward.isDefEq.respectTransparency false

private def laurentUnit : (LaurentPolynomial ℝ)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; norm_num
  inv_val := by rw [← LaurentPolynomial.T_add]; norm_num

private def laurentPointUnit {A : Type*} [CommRing A] [Algebra ℝ A] :
    WithConv (LaurentPolynomial ℝ →ₐ[ℝ] A) →* Aˣ where
  toFun p := Units.map p.ofConv.toMonoidHom laurentUnit
  map_one' := by
    apply Units.ext
    change algebraMap ℝ A
      ((Bialgebra.counitAlgHom ℝ (LaurentPolynomial ℝ)) (LaurentPolynomial.T 1)) = 1
    simp
  map_mul' p q := by
    apply Units.ext
    change (LinearMap.mul' ℝ A)
      (TensorProduct.map p.ofConv.toLinearMap q.ofConv.toLinearMap
        (CoalgebraStruct.comul (LaurentPolynomial.T (R := ℝ) 1))) =
      p.ofConv (LaurentPolynomial.T 1) * q.ofConv (LaurentPolynomial.T 1)
    have hc : CoalgebraStruct.comul (LaurentPolynomial.T (R := ℝ) 1) =
        LaurentPolynomial.T 1 ⊗ₜ[ℝ] LaurentPolynomial.T 1 :=
      (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℝ) (A := ℝ) (1 : ℤ)).comul_eq_tmul_self
    rw [hc]
    rfl

private def weightDiagonal (n : ℕ) (m : Fin n → ℤ)
    {A : Type*} [CommRing A] : Aˣ →* Matrix.GeneralLinearGroup (Fin n) A where
  toFun x :=
    { val := Matrix.diagonal fun i ↦ ((x ^ m i : Aˣ) : A)
      inv := Matrix.diagonal fun i ↦ (((x ^ m i)⁻¹ : Aˣ) : A)
      val_inv := by
        simp only [Matrix.diagonal_mul_diagonal, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, Matrix.diagonal_one]
      inv_val := by
        simp only [Matrix.diagonal_mul_diagonal, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, Matrix.diagonal_one] }
  map_one' := by
    apply Units.ext
    simp
  map_mul' x y := by
    apply Units.ext
    simp only [Matrix.diagonal_mul_diagonal, mul_zpow, Units.val_mul]

private theorem weightDiagonal_map (n : ℕ) (m : Fin n → ℤ)
    {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (x : Aˣ) :
    Matrix.GeneralLinearGroup.map f (weightDiagonal n m x) =
      weightDiagonal n m (Units.map f.toMonoidHom x) := by
  apply Units.ext
  change (Matrix.diagonal fun i ↦ ((x ^ m i : Aˣ) : A)).map f =
    Matrix.diagonal fun i ↦ (((Units.map f.toMonoidHom x) ^ m i : Bˣ) : B)
  rw [Matrix.diagonal_map f.map_zero]
  congr 1
  funext i
  exact congrArg Units.val ((Units.map f.toMonoidHom).map_zpow x (m i))

private def conjugatedWeightDiagonal (n : ℕ) (m : Fin n → ℤ)
    (P : Matrix.GeneralLinearGroup (Fin n) ℝ)
    {A : Type*} [CommRing A] [Algebra ℝ A] :
    Aˣ →* Matrix.GeneralLinearGroup (Fin n) A :=
  (MulAut.conj (Matrix.GeneralLinearGroup.map (algebraMap ℝ A) P)).toMonoidHom.comp
    (weightDiagonal n m)

private theorem conjugatedWeightDiagonal_map (n : ℕ) (m : Fin n → ℤ)
    (P : Matrix.GeneralLinearGroup (Fin n) ℝ)
    {A B : Type*} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]
    (f : A →ₐ[ℝ] B) (x : Aˣ) :
    Matrix.GeneralLinearGroup.map f.toRingHom (conjugatedWeightDiagonal n m P x) =
      conjugatedWeightDiagonal n m P (Units.map f.toMonoidHom x) := by
  have hP : Matrix.GeneralLinearGroup.map f.toRingHom
      (Matrix.GeneralLinearGroup.map (algebraMap ℝ A) P) =
      Matrix.GeneralLinearGroup.map (algebraMap ℝ B) P := by
    apply Units.ext
    ext i j
    exact f.commutes (P i j)
  change Matrix.GeneralLinearGroup.map f.toRingHom
      (Matrix.GeneralLinearGroup.map (algebraMap ℝ A) P * weightDiagonal n m x *
        (Matrix.GeneralLinearGroup.map (algebraMap ℝ A) P)⁻¹) =
    Matrix.GeneralLinearGroup.map (algebraMap ℝ B) P *
      weightDiagonal n m (Units.map f.toMonoidHom x) *
      (Matrix.GeneralLinearGroup.map (algebraMap ℝ B) P)⁻¹
  rw [map_mul, map_mul, map_inv, hP, weightDiagonal_map]

private def laurentConvolutionMulEquiv {A : Type*} [CommRing A] [Algebra ℝ A] :
    (LaurentPolynomial ℝ →ₐ[ℝ] A) ≃* WithConv (LaurentPolynomial ℝ →ₐ[ℝ] A) where
  toFun := WithConv.toConv
  invFun := WithConv.ofConv
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' f g := by
    apply WithConv.ext
    apply AlgHom.ext
    intro a
    rfl

local instance realSectionAlgebra (T : Over (Spec (CommRingCat.of ℝ))) :
    Algebra ℝ Γ(T.left, ⊤) :=
  Langlands.AlgebraicGeometry.AlgHomPointsPresheaf.gammaAlgebra (CommRingCat.of ℝ) T

/-- Points of the general linear group on a test scheme are invertible
matrices with entries in its global sections.

Blueprint: tori.general_linear_weight_cocharacter
-/
def generalLinearGammaPoints (n : ℕ) (T : Over (Spec (CommRingCat.of ℝ))) :
    (T ⟶ (TauCeti.GeneralLinear.groupScheme ℝ n).X) ≃*
      Matrix.GeneralLinearGroup (Fin n) Γ(T.left, ⊤) :=
  (TauCeti.CommHopfAlgCat.schemePointsAlgΓMulEquiv
    (TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n) T).trans
      (TauCeti.GeneralLinear.pointsMulEquiv (R := ℝ) n)

/-- Precomposition of a point pulls back its matrix entries.

Blueprint: tori.general_linear_weight_cocharacter
-/
theorem generalLinearGammaPoints_precomp (n : ℕ)
    {S T : Over (Spec (CommRingCat.of ℝ))} (f : S ⟶ T)
    (p : T ⟶ (TauCeti.GeneralLinear.groupScheme ℝ n).X) :
    generalLinearGammaPoints n S (f ≫ p) =
      Matrix.GeneralLinearGroup.map
        ((algΓ (CommRingCat.of ℝ)).map f).unop.hom.toRingHom
        (generalLinearGammaPoints n T p) := by
  have hp := TauCeti.CommHopfAlgCat.schemePointsAlgΓMulEquiv_precomp
    (TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n) f p
  have hm := TauCeti.GeneralLinear.pointsMulEquiv_mapValue (R := ℝ) n
    ((algΓ (CommRingCat.of ℝ)).map f).unop.hom
    (TauCeti.CommHopfAlgCat.schemePointsAlgΓMulEquiv
      (TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n) T p)
  exact (congrArg (TauCeti.GeneralLinear.pointsMulEquiv (R := ℝ)
    (A := ((algΓ (CommRingCat.of ℝ)).obj S).unop) n) hp).trans hm

private def gmGammaIso :
    yonedaGrp.obj (𝔾ₘ (CommRingCat.of ℝ)) ≅
      Langlands.AlgebraicGeometry.AlgHomPointsPresheaf.pointsPresheaf
        (CommRingCat.of ℝ) (LaurentPolynomial ℝ) :=
  yonedaGrpObjIsoOfRepresentableBy
    (Langlands.AlgebraicGeometry.AlgHomPointsPresheaf.specObjOver
      (CommRingCat.of ℝ) (LaurentPolynomial ℝ))
    (Langlands.AlgebraicGeometry.AlgHomPointsPresheaf.pointsPresheaf
      (CommRingCat.of ℝ) (LaurentPolynomial ℝ))
    (Langlands.AlgebraicGeometry.AlgHomPointsPresheaf.specRepresentability
      (CommRingCat.of ℝ) (LaurentPolynomial ℝ))

private def weightPointsApp (n : ℕ) (m : Fin n → ℤ)
    (P : Matrix.GeneralLinearGroup (Fin n) ℝ) (T : Over (Spec (CommRingCat.of ℝ))) :
    (T ⟶ (𝔾ₘ (CommRingCat.of ℝ)).X) →*
      (T ⟶ (TauCeti.GeneralLinear.groupScheme ℝ n).X) :=
  (generalLinearGammaPoints n T).symm.toMonoidHom.comp
    ((conjugatedWeightDiagonal n m P).comp
      (laurentPointUnit.comp
        (laurentConvolutionMulEquiv.toMonoidHom.comp (gmGammaIso.hom.app (op T)).hom)))

private theorem generalLinearGammaPoints_weightPointsApp (n : ℕ) (m : Fin n → ℤ)
    (P : Matrix.GeneralLinearGroup (Fin n) ℝ) (T : Over (Spec (CommRingCat.of ℝ)))
    (p : T ⟶ (𝔾ₘ (CommRingCat.of ℝ)).X) :
    generalLinearGammaPoints n T (weightPointsApp n m P T p) =
      conjugatedWeightDiagonal n m P
        (laurentPointUnit (WithConv.toConv (gmGammaIso.hom.app (op T) p))) := by
  exact (generalLinearGammaPoints n T).apply_symm_apply _

private def weightPointsNat (n : ℕ) (m : Fin n → ℤ)
    (P : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    yonedaGrp.obj (𝔾ₘ (CommRingCat.of ℝ)) ⟶
      yonedaGrp.obj (TauCeti.GeneralLinear.groupScheme ℝ n) where
  app T := GrpCat.ofHom (weightPointsApp n m P T.unop)
  naturality {S T} f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    apply (generalLinearGammaPoints n T.unop).injective
    symm
    change generalLinearGammaPoints n T.unop (f.unop ≫ weightPointsApp n m P S.unop p) =
      generalLinearGammaPoints n T.unop (weightPointsApp n m P T.unop (f.unop ≫ p))
    rw [generalLinearGammaPoints_precomp, generalLinearGammaPoints_weightPointsApp,
      generalLinearGammaPoints_weightPointsApp]
    let qS : LaurentPolynomial ℝ →ₐ[ℝ] Γ(S.unop.left, ⊤) := gmGammaIso.hom.app S p
    let qT : LaurentPolynomial ℝ →ₐ[ℝ] Γ(T.unop.left, ⊤) :=
      gmGammaIso.hom.app T (f.unop ≫ p)
    let ψ : Γ(S.unop.left, ⊤) →ₐ[ℝ] Γ(T.unop.left, ⊤) :=
      ((algΓ (CommRingCat.of ℝ)).map f.unop).unop.hom
    have hu : Units.map ψ.toMonoidHom (laurentPointUnit (WithConv.toConv qS)) =
        laurentPointUnit (WithConv.toConv qT) := by
      apply Units.ext
      have hgm := (congr($(gmGammaIso.hom.naturality f) p)).symm
      change ((Langlands.AlgebraicGeometry.AlgHomPointsPresheaf.gammaAlgHom
        (CommRingCat.of ℝ) f.unop).comp qS) = qT at hgm
      exact congrArg (fun q ↦ q (LaurentPolynomial.T 1)) hgm
    exact (conjugatedWeightDiagonal_map n m P ψ
      (laurentPointUnit (WithConv.toConv qS))).trans
        (congrArg (conjugatedWeightDiagonal n m P) hu)

/-- The algebraic cocharacter obtained by conjugating an integral diagonal
weight action by an invertible real matrix.

Blueprint: tori.general_linear_weight_cocharacter
-/
def generalLinearWeightCocharacter (n : ℕ) (m : Fin n → ℤ)
    (P : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    CocharacterGroup (CommRingCat.of ℝ) (TauCeti.GeneralLinear.groupScheme ℝ n) :=
  yonedaGrpFullyFaithful.preimage (weightPointsNat n m P)

private theorem generalLinearWeightCocharacter_map (n : ℕ) (m : Fin n → ℤ)
    (P : Matrix.GeneralLinearGroup (Fin n) ℝ) (T : Over (Spec (CommRingCat.of ℝ)))
    (p : T ⟶ (𝔾ₘ (CommRingCat.of ℝ)).X) :
    p ≫ (generalLinearWeightCocharacter n m P).hom.hom = weightPointsApp n m P T p := by
  exact congrArg (fun u : yonedaGrp.obj (𝔾ₘ (CommRingCat.of ℝ)) ⟶
    yonedaGrp.obj (TauCeti.GeneralLinear.groupScheme ℝ n) ↦ (u.app (op T)) p)
      (yonedaGrpFullyFaithful.map_preimage (weightPointsNat n m P))

private theorem schemePointsGamma_apply
    (H : CommHopfAlgCat ℝ) (T : Over (Spec (CommRingCat.of ℝ)))
    (p : T ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of ℝ))) (a : H) :
    (TauCeti.CommHopfAlgCat.schemePointsAlgΓMulEquiv H T p).ofConv a =
      p.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of H)).inv a) := by
  rw [TauCeti.CommHopfAlgCat.schemePointsAlgΓMulEquiv_apply]
  rfl

private theorem generalLinearGammaPoints_apply (n : ℕ)
    (T : Over (Spec (CommRingCat.of ℝ)))
    (p : T ⟶ (TauCeti.GeneralLinear.groupScheme ℝ n).X) (i j : Fin n) :
    generalLinearGammaPoints n T p i j =
      p.left.appTop ((Scheme.ΓSpecIso
        (CommRingCat.of (TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n))).inv
          (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv ℝ n
            (TauCeti.GeneralLinear.coordinateRingMap ℝ n (MvPolynomial.X (i, j))))) := by
  exact schemePointsGamma_apply _ T p _

/-- The canonical global-sections isomorphism on an affine test scheme,
viewed as a homomorphism of real algebras.

Blueprint: tori.general_linear_weight_cocharacter
-/
def gammaSpecAlgHom (A : Type) [CommRing A] [Algebra ℝ A] :
    Γ((specOver ℝ A).left, ⊤) →ₐ[ℝ] A where
  __ := (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
  commutes' r := by
    change (((Spec.map (CommRingCat.ofHom (algebraMap ℝ A))).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom)
        ((Scheme.ΓSpecIso (CommRingCat.of ℝ)).inv r)) = algebraMap ℝ A r
    rw [Scheme.ΓSpecIso_naturality]
    simp

/-- On an affine test scheme the global-sections matrix is the ordinary
algebra-valued matrix under the canonical isomorphism.

Blueprint: tori.general_linear_weight_cocharacter
-/
theorem generalLinearGammaPoints_spec (n : ℕ)
    (A : Type) [CommRing A] [Algebra ℝ A]
    (p : specOver ℝ A ⟶ (TauCeti.GeneralLinear.groupScheme ℝ n).X) :
    Matrix.GeneralLinearGroup.map (gammaSpecAlgHom A).toRingHom
      (generalLinearGammaPoints n (specOver ℝ A) p) =
      TauCeti.GeneralLinear.schemePointsMulEquiv n A p := by
  let e := TauCeti.GeneralLinear.groupSchemePointMulEquiv (R := ℝ) n A
  obtain ⟨q, rfl⟩ := e.surjective p
  rw [TauCeti.GeneralLinear.schemePointsMulEquiv_groupSchemePointMulEquiv]
  apply Units.ext
  ext i j
  change (gammaSpecAlgHom A) (generalLinearGammaPoints n (specOver ℝ A) (e q) i j) = _
  rw [generalLinearGammaPoints_apply, TauCeti.GeneralLinear.pointsMulEquiv_apply,
    TauCeti.GeneralLinear.pointToGeneralLinear_apply]
  let a := TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv ℝ n
    (TauCeti.GeneralLinear.coordinateRingMap ℝ n (MvPolynomial.X (i, j)))
  change (Scheme.ΓSpecIso (CommRingCat.of A)).hom
    ((e q).left.appTop ((Scheme.ΓSpecIso
      (CommRingCat.of (TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n))).inv a)) = q.ofConv a
  have hl := TauCeti.GeneralLinear.groupSchemePointMulEquiv_apply_left (R := ℝ) n A q
  rw [hl]
  simp only [eqToHom_refl, Category.comp_id]
  change (((Spec.map (CommRingCat.ofHom q.ofConv)).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom)
      ((Scheme.ΓSpecIso
        (CommRingCat.of (TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n))).inv a)) = q.ofConv a
  rw [Scheme.ΓSpecIso_naturality]
  simp

private theorem generalLinearWeightCocharacter_real (n : ℕ) (m : Fin n → ℤ)
    (P : Matrix.GeneralLinearGroup (Fin n) ℝ) (x : ℝˣ) :
    TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ
      (cocharacterRealMap (generalLinearWeightCocharacter n m P) x) =
      conjugatedWeightDiagonal n m P x := by
  let T := specOver ℝ ℝ
  let u := laurentPointUnit (WithConv.toConv (gmGammaIso.hom.app (op T) (gmRealPoint x)))
  have hu : Units.map (gammaSpecAlgHom ℝ).toMonoidHom u = x := by
    apply Units.ext
    change (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom
      ((gmRealPoint x).left.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℝ))).inv
          (LaurentPolynomial.T 1))) = (x : ℝ)
    rw [gmRealPoint, gmPoint_appTop_eq_eval]
    simp
  have hΓ : generalLinearGammaPoints n T
      (cocharacterRealMap (generalLinearWeightCocharacter n m P) x) =
      conjugatedWeightDiagonal n m P u := by
    change generalLinearGammaPoints n T
      (gmRealPoint x ≫ (generalLinearWeightCocharacter n m P).hom.hom) = _
    rw [generalLinearWeightCocharacter_map]
    exact generalLinearGammaPoints_weightPointsApp n m P T (gmRealPoint x)
  calc
    _ = Matrix.GeneralLinearGroup.map (gammaSpecAlgHom ℝ).toRingHom
        (generalLinearGammaPoints n T
          (cocharacterRealMap (generalLinearWeightCocharacter n m P) x)) :=
      (generalLinearGammaPoints_spec n ℝ _).symm
    _ = Matrix.GeneralLinearGroup.map (gammaSpecAlgHom ℝ).toRingHom
        (conjugatedWeightDiagonal n m P u) := congrArg _ hΓ
    _ = conjugatedWeightDiagonal n m P
        (Units.map (gammaSpecAlgHom ℝ).toMonoidHom u) :=
      conjugatedWeightDiagonal_map n m P (gammaSpecAlgHom ℝ) u
    _ = conjugatedWeightDiagonal n m P x := congrArg _ hu

/-- The original real-point matrix of the constructed algebraic cocharacter
is the conjugated diagonal of the prescribed integer powers, for every real unit.

Blueprint: tori.general_linear_weight_cocharacter
-/
theorem generalLinearWeightCocharacter_real_matrix (n : ℕ) (m : Fin n → ℤ)
    (P : Matrix.GeneralLinearGroup (Fin n) ℝ) (x : ℝˣ) :
    (TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ
      (cocharacterRealMap (generalLinearWeightCocharacter n m P) x) :
        Matrix (Fin n) (Fin n) ℝ) =
      (P : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i ↦ ((x ^ m i : ℝˣ) : ℝ)) *
          ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
  have hP : Matrix.GeneralLinearGroup.map (algebraMap ℝ ℝ) P = P := by
    apply Units.ext
    ext i j
    rfl
  rw [generalLinearWeightCocharacter_real]
  change ((Matrix.GeneralLinearGroup.map (algebraMap ℝ ℝ) P * weightDiagonal n m x *
    (Matrix.GeneralLinearGroup.map (algebraMap ℝ ℝ) P)⁻¹ :
      Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = _
  rw [hP]
  rfl

private theorem generalLinearWeightCocharacter_real_column
    (n : ℕ) (m : Fin n → ℤ) (P : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (x : ℝˣ) (i : Fin n) :
    (TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ
      (cocharacterRealMap (generalLinearWeightCocharacter n m P) x) : Matrix (Fin n) (Fin n) ℝ)
        *ᵥ ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i 1) =
      ((x ^ m i : ℝˣ) : ℝ) • ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i 1) := by
  have hP : Matrix.GeneralLinearGroup.map (algebraMap ℝ ℝ) P = P := by
    apply Units.ext
    ext j k
    rfl
  have heq : TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ
      (cocharacterRealMap (generalLinearWeightCocharacter n m P) x) * P =
        P * weightDiagonal n m x := by
    rw [generalLinearWeightCocharacter_real]
    change (Matrix.GeneralLinearGroup.map (algebraMap ℝ ℝ) P * weightDiagonal n m x *
      (Matrix.GeneralLinearGroup.map (algebraMap ℝ ℝ) P)⁻¹) * P = P * weightDiagonal n m x
    rw [hP]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  have hd : (weightDiagonal n m x : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i 1 =
      ((x ^ m i : ℝˣ) : ℝ) • (Pi.single i 1 : Fin n → ℝ) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [weightDiagonal, Matrix.mulVec_diagonal]
    · simp [weightDiagonal, Matrix.mulVec_diagonal, hj]
  calc
    _ = ((TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ
        (cocharacterRealMap (generalLinearWeightCocharacter n m P) x) :
          Matrix (Fin n) (Fin n) ℝ) * (P : Matrix (Fin n) (Fin n) ℝ)) *ᵥ Pi.single i 1 :=
      Matrix.mulVec_mulVec _ _ _
    _ = ((P : Matrix (Fin n) (Fin n) ℝ) *
        (weightDiagonal n m x : Matrix (Fin n) (Fin n) ℝ)) *ᵥ Pi.single i 1 :=
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M *ᵥ Pi.single i 1)
        (congrArg Units.val heq)
    _ = (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ
        ((weightDiagonal n m x : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i 1) :=
      (Matrix.mulVec_mulVec _ _ _).symm
    _ = _ := by rw [hd, Matrix.mulVec_smul]

private theorem hasDerivAt_generalLinearWeightCocharacter_column
    (n : ℕ) (m : Fin n → ℤ) (P : Matrix.GeneralLinearGroup (Fin n) ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦
      (TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ
        (cocharacterRealMap (generalLinearWeightCocharacter n m P)
          (Units.mk0 (Real.exp t) (Real.exp_ne_zero t))) : Matrix (Fin n) (Fin n) ℝ)
            *ᵥ ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i 1))
      ((m i : ℝ) • ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i 1)) 0 := by
  have hfn : (fun t : ℝ ↦
      (TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ
        (cocharacterRealMap (generalLinearWeightCocharacter n m P)
          (Units.mk0 (Real.exp t) (Real.exp_ne_zero t))) : Matrix (Fin n) (Fin n) ℝ)
            *ᵥ ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i 1)) =
      fun t : ℝ ↦ Real.exp ((m i : ℝ) * t) •
        ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i 1) := by
    funext t
    rw [generalLinearWeightCocharacter_real_column]
    congr 1
    rw [Units.val_zpow_eq_zpow_val]
    change Real.exp t ^ m i = Real.exp ((m i : ℝ) * t)
    simpa only [← Real.exp_eq_exp_ℝ, zsmul_eq_mul] using
      (NormedSpace.exp_zsmul (m i) t).symm
  rw [hfn]
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp ((m i : ℝ) * t)) (m i : ℝ) 0 := by
    simpa only [id_eq, mul_zero, Real.exp_zero, mul_one, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).const_mul (m i : ℝ)).exp
  exact hd.smul_const _

private theorem exists_matrix_unit_basis (n : ℕ) (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    ∃ P : Matrix.GeneralLinearGroup (Fin n) ℝ,
      ∀ i, (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i 1 = b i := by
  let P : Matrix.GeneralLinearGroup (Fin n) ℝ := Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv b.equivFun.symm)
  refine ⟨P, fun i ↦ ?_⟩
  have he := Matrix.GeneralLinearGroup.toLin.apply_symm_apply
    (LinearMap.GeneralLinearGroup.ofLinearEquiv b.equivFun.symm)
  have hi := congrArg (fun U : LinearMap.GeneralLinearGroup ℝ (Fin n → ℝ) ↦
    (U : Module.End ℝ (Fin n → ℝ)) (Pi.single i 1)) he
  change (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i 1 =
    b.equivFun.symm (Pi.single i 1) at hi
  refine hi.trans ?_
  apply b.equivFun.injective
  ext j
  simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]

/-- Construct an actual algebraic cocharacter with the prescribed integral
weights on the given real basis, and compute the positive exponential
curve's derivative on that same basis.

Blueprint: tori.general_linear_weight_cocharacter
-/
theorem exists_generalLinear_weight_cocharacter
    (n : ℕ) (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (m : Fin n → ℤ) :
    ∃ f : CocharacterGroup (CommRingCat.of ℝ) (TauCeti.GeneralLinear.groupScheme ℝ n),
      (∀ (x : ℝˣ) (i : Fin n),
        (TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ (cocharacterRealMap f x) :
          Matrix (Fin n) (Fin n) ℝ) *ᵥ b i = ((x ^ m i : ℝˣ) : ℝ) • b i) ∧
      (∀ i : Fin n, HasDerivAt (fun t : ℝ ↦
        (TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ
          (cocharacterRealMap f (Units.mk0 (Real.exp t) (Real.exp_ne_zero t))) :
            Matrix (Fin n) (Fin n) ℝ) *ᵥ b i) ((m i : ℝ) • b i) 0) := by
  obtain ⟨P, hP⟩ := exists_matrix_unit_basis n b
  refine ⟨generalLinearWeightCocharacter n m P, ?_, ?_⟩
  · intro x i
    simpa only [hP] using generalLinearWeightCocharacter_real_column n m P x i
  · intro i
    simpa only [hP] using hasDerivAt_generalLinearWeightCocharacter_column n m P i

end Langlands.Tori

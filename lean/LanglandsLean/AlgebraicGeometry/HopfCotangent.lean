import LanglandsLean.AlgebraicGeometry.AffineEtaleDifferentials
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.CotangentBaseChange
import Mathlib.RingTheory.Kaehler.Basic
import TauCeti.Algebra.HopfAlgebra.TensorShear
import TauCeti.Algebra.TensorProduct.Ideal

/-! # Cotangent trivialization for affine group schemes -/

noncomputable section

open Algebra Algebra.TensorProduct TensorProduct
open TauCeti.HopfAlgebra

namespace Langlands.AlgebraicGeometry

variable (k A : Type*) [Field k] [CommRing A] [HopfAlgebra k A]

/-- The augmentation ideal is the ideal of the identity of the affine group.

Blueprint: affine_group_schemes.hopf_cotangent
-/
abbrev hopfAugmentationIdeal : Ideal A :=
  RingHom.ker (Bialgebra.counitAlgHom k A)

private abbrev extendedAugmentation : Ideal (A ⊗[k] A) :=
  (hopfAugmentationIdeal k A).map
    (Algebra.TensorProduct.includeRight.toRingHom : A →+* A ⊗[k] A)

private def counitProjection : A ⊗[k] A →ₐ[k] A :=
  (Algebra.TensorProduct.rid k k A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.counitAlgHom k A))

private theorem counitProjection_tmul (a b : A) :
    counitProjection k A (a ⊗ₜ[k] b) = (Bialgebra.counitAlgHom k A b) • a := by
  simp [counitProjection]

private theorem counitProjection_comul (a : A) :
    counitProjection k A (Coalgebra.comul (R := k) a) = a := by
  have hlin :
      (Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.counitAlgHom k A)).toLinearMap =
        (Coalgebra.counit (R := k) (A := A)).lTensor A := by
    apply TensorProduct.ext'
    intro x y
    rfl
  change Algebra.TensorProduct.rid k k A
    ((Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.counitAlgHom k A)).toLinearMap
      (Coalgebra.comul (R := k) a)) = a
  rw [hlin, Coalgebra.lTensor_counit_comul]
  simp

private theorem counitProjection_comp_shear :
    (counitProjection k A).comp (tensorShearMulRight (R := k) (H := A)).toAlgHom =
      Algebra.TensorProduct.lmul' k := by
  apply Algebra.TensorProduct.ext'
  intro a b
  change counitProjection k A (tensorShearMulRight (R := k) (a ⊗ₜ[k] b)) = a * b
  rw [tensorShearMulRight_tmul, map_mul, counitProjection_comul]
  have h : counitProjection k A (a ⊗ₜ[k] (1 : A)) = a := by
    simp [counitProjection]
  rw [h]

private theorem ker_counitProjection :
    RingHom.ker (counitProjection k A) = extendedAugmentation k A := by
  have hε : Function.Surjective (Bialgebra.counitAlgHom k A) :=
    fun a ↦ ⟨algebraMap k A a, (Bialgebra.counitAlgHom k A).commutes a⟩
  have hker := AlgHom.ker_tensorProduct_map_eq_leftTensorIdeal_sup_rightTensorIdeal
    (AlgHom.id k A) (Bialgebra.counitAlgHom k A) Function.surjective_id hε
  have h₁ : RingHom.ker (AlgHom.id k A) = ⊥ := by
    ext x
    simp [RingHom.mem_ker]
  rw [h₁, Ideal.leftTensorIdeal_def, Ideal.map_bot, bot_sup_eq] at hker
  rw [Ideal.rightTensorIdeal_def] at hker
  refine Eq.trans ?_ hker
  ext x
  simp only [RingHom.mem_ker, counitProjection, AlgHom.comp_apply]
  exact (Algebra.TensorProduct.rid k k A).map_eq_zero_iff

private theorem shear_mem_iff (x : A ⊗[k] A) :
    tensorShearMulRight (R := k) x ∈ extendedAugmentation k A ↔
      x ∈ KaehlerDifferential.ideal k A := by
  rw [← ker_counitProjection]
  change counitProjection k A (tensorShearMulRight (R := k) x) = 0 ↔
    Algebra.TensorProduct.lmul' k x = 0
  exact Eq.congr (DFunLike.congr_fun (counitProjection_comp_shear k A) x) rfl

private def shearOverLeft : A ⊗[k] A ≃ₐ[A] A ⊗[k] A :=
  AlgEquiv.ofRingEquiv (f := (tensorShearMulRight (R := k) (H := A)).toRingEquiv) (by
    intro a
    change tensorShearMulRight (R := k) (a ⊗ₜ[k] (1 : A)) = a ⊗ₜ[k] (1 : A)
    simp)

private theorem shearOverLeft_mem (x : A ⊗[k] A) :
    shearOverLeft k A x ∈ extendedAugmentation k A ↔ x ∈ KaehlerDifferential.ideal k A :=
  shear_mem_iff k A x

private def shearCotangent :
    Ω[A⁄k] ≃ₗ[A] (extendedAugmentation k A).Cotangent := by
  let T := shearOverLeft k A
  let I := KaehlerDifferential.ideal k A
  let J := extendedAugmentation k A
  have hT : I ≤ J.comap T.toAlgHom := fun _ hx ↦ (shearOverLeft_mem k A _).mpr hx
  have hS : J ≤ I.comap T.symm.toAlgHom := by
    intro x hx
    apply (shearOverLeft_mem k A (T.symm x)).mp
    change T (T.symm x) ∈ J
    simpa only [T.apply_symm_apply] using hx
  let f := Ideal.mapCotangent I J T.toAlgHom hT
  let g := Ideal.mapCotangent J I T.symm.toAlgHom hS
  change I.Cotangent ≃ₗ[A] J.Cotangent
  refine LinearEquiv.ofLinearMap f g ?_ ?_
  · apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective J x
    change f (g (J.toCotangent x)) = J.toCotangent x
    simp only [f, g, Ideal.mapCotangent_toCotangent]
    congr 1
    apply Subtype.ext
    exact T.apply_symm_apply x
  · apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective I x
    change g (f (I.toCotangent x)) = I.toCotangent x
    simp only [f, g, Ideal.mapCotangent_toCotangent]
    congr 1
    apply Subtype.ext
    exact T.symm_apply_apply x

/-- The module of differentials of a commutative Hopf algebra is obtained
by extending the cotangent space at its identity.

Blueprint: affine_group_schemes.hopf_cotangent
-/
def hopfCotangentEquiv :
    Ω[A⁄k] ≃ₗ[A] A ⊗[k] (hopfAugmentationIdeal k A).Cotangent :=
  (shearCotangent k A).trans ((hopfAugmentationIdeal k A).tensorCotangentEquiv k A).symm

private def augmentationPart : A →ₗ[k] hopfAugmentationIdeal k A :=
  (LinearMap.id - (Algebra.linearMap k A).comp (Bialgebra.counitAlgHom k A).toLinearMap).codRestrict
    ((hopfAugmentationIdeal k A).restrictScalars k) (by
      intro x
      change Bialgebra.counitAlgHom k A
        (x - algebraMap k A (Bialgebra.counitAlgHom k A x)) = 0
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self])

/-- The cotangent class of an element after subtracting its augmentation.

Blueprint: affine_group_schemes.hopf_cotangent
-/
def hopfAugmentationClass : A →ₗ[k] (hopfAugmentationIdeal k A).Cotangent :=
  ((hopfAugmentationIdeal k A).toCotangent.restrictScalars k).comp (augmentationPart k A)

private def extendedAugmentationPart : A ⊗[k] A →ₗ[k] extendedAugmentation k A :=
  (LinearMap.id - (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).toLinearMap.comp
    (counitProjection k A).toLinearMap).codRestrict
    ((extendedAugmentation k A).restrictScalars k) (by
      intro x
      rw [Submodule.restrictScalars_mem, ← ker_counitProjection]
      change counitProjection k A (x - counitProjection k A x ⊗ₜ[k] (1 : A)) = 0
      rw [map_sub, counitProjection_tmul, map_one, one_smul, sub_self])

private theorem extendedAugmentationPart_tmul (a b : A) :
    (extendedAugmentationPart k A (a ⊗ₜ[k] b) : A ⊗[k] A) =
      a ⊗ₜ[k] (augmentationPart k A b : A) := by
  simp only [extendedAugmentationPart, augmentationPart]
  change a ⊗ₜ[k] b - counitProjection k A (a ⊗ₜ[k] b) ⊗ₜ[k] (1 : A) =
    a ⊗ₜ[k] (b - algebraMap k A (Bialgebra.counitAlgHom k A b))
  rw [counitProjection_tmul, TensorProduct.tmul_sub, Algebra.algebraMap_eq_smul_one,
    TensorProduct.smul_tmul]

private theorem extendedCotangentProjection_eq :
    ((extendedAugmentation k A).toCotangent.restrictScalars k).comp
        (extendedAugmentationPart k A) =
      (((hopfAugmentationIdeal k A).tensorCotangentEquiv k A).toLinearMap.restrictScalars k).comp
        (TensorProduct.map LinearMap.id (hopfAugmentationClass k A)) := by
  apply TensorProduct.ext'
  intro a b
  change (extendedAugmentation k A).toCotangent (extendedAugmentationPart k A (a ⊗ₜ[k] b)) =
    (hopfAugmentationIdeal k A).tensorCotangentEquiv k A
      (TensorProduct.map LinearMap.id (hopfAugmentationClass k A) (a ⊗ₜ[k] b))
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  change _ = (hopfAugmentationIdeal k A).tensorCotangentEquiv k A
    (a ⊗ₜ[k] (hopfAugmentationIdeal k A).toCotangent (augmentationPart k A b))
  rw [Ideal.tensorCotangentEquiv_tmul]
  change ((extendedAugmentation k A).toCotangent.restrictScalars A) _ =
    a • ((extendedAugmentation k A).toCotangent.restrictScalars A) _
  rw [← map_smul]
  congr 1
  apply Subtype.ext
  rw [extendedAugmentationPart_tmul]
  change a ⊗ₜ[k] (augmentationPart k A b : A) =
    a • ((1 : A) ⊗ₜ[k] (augmentationPart k A b : A))
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Under cotangent trivialization, the universal differential is
comultiplication followed by the augmentation class on the right factor.

Blueprint: affine_group_schemes.hopf_cotangent
-/
theorem hopfCotangentEquiv_D (a : A) :
    hopfCotangentEquiv k A (KaehlerDifferential.D k A a) =
      TensorProduct.map LinearMap.id (hopfAugmentationClass k A) (Coalgebra.comul (R := k) a) := by
  apply ((hopfAugmentationIdeal k A).tensorCotangentEquiv k A).injective
  change (hopfAugmentationIdeal k A).tensorCotangentEquiv k A
      (((hopfAugmentationIdeal k A).tensorCotangentEquiv k A).symm
        (shearCotangent k A (KaehlerDifferential.D k A a))) = _
  rw [LinearEquiv.apply_symm_apply]
  have hproj := LinearMap.congr_fun (extendedCotangentProjection_eq k A)
    (Coalgebra.comul (R := k) a)
  change (extendedAugmentation k A).toCotangent
      (extendedAugmentationPart k A (Coalgebra.comul (R := k) a)) =
    (hopfAugmentationIdeal k A).tensorCotangentEquiv k A
      (TensorProduct.map LinearMap.id (hopfAugmentationClass k A)
        (Coalgebra.comul (R := k) a)) at hproj
  refine Eq.trans ?_ hproj
  change shearCotangent k A ((KaehlerDifferential.DLinearMap k A) a) = _
  rw [KaehlerDifferential.DLinearMap_apply]
  change (extendedAugmentation k A).toCotangent
      ⟨tensorShearMulRight (R := k) ((1 : A) ⊗ₜ[k] a - a ⊗ₜ[k] (1 : A)), _⟩ =
    (extendedAugmentation k A).toCotangent
      (extendedAugmentationPart k A (Coalgebra.comul (R := k) a))
  congr 1
  apply Subtype.ext
  change tensorShearMulRight (R := k) ((1 : A) ⊗ₜ[k] a - a ⊗ₜ[k] (1 : A)) =
    Coalgebra.comul (R := k) a - counitProjection k A (Coalgebra.comul (R := k) a) ⊗ₜ[k] (1 : A)
  rw [map_sub, counitProjection_comul]
  simp [← Algebra.TensorProduct.one_def]

section Naturality

variable {B : Type*} [CommRing B] [HopfAlgebra k B]

private theorem counit_map (f : A →ₐc[k] B) (a : A) :
    Bialgebra.counitAlgHom k B (f a) = Bialgebra.counitAlgHom k A a :=
  CoalgHomClass.counit_comp_apply f a

/-- A bialgebra homomorphism induces the map on the cotangent spaces
at the identities of its affine groups.

Blueprint: affine_group_schemes.hopf_cotangent
-/
def hopfAugmentationCotangentMap (f : A →ₐc[k] B) :
    (hopfAugmentationIdeal k A).Cotangent →ₗ[k] (hopfAugmentationIdeal k B).Cotangent :=
  Ideal.mapCotangent (hopfAugmentationIdeal k A) (hopfAugmentationIdeal k B) f.toAlgHom
    (fun a ha ↦ (counit_map k A f a).trans ha)

@[simp]
theorem hopfAugmentationCotangentMap_class (f : A →ₐc[k] B) (a : A) :
    hopfAugmentationCotangentMap k A f (hopfAugmentationClass k A a) =
      hopfAugmentationClass k B (f a) := by
  change (hopfAugmentationIdeal k B).toCotangent
      ⟨f (augmentationPart k A a),
        (counit_map k A f (augmentationPart k A a)).trans (augmentationPart k A a).property⟩ =
    (hopfAugmentationIdeal k B).toCotangent (augmentationPart k B (f a))
  apply congrArg (hopfAugmentationIdeal k B).toCotangent
  apply Subtype.ext
  change f (a - algebraMap k A (Bialgebra.counitAlgHom k A a)) =
    f a - algebraMap k B (Bialgebra.counitAlgHom k B (f a))
  rw [map_sub, AlgHomClass.commutes, counit_map]

variable [Algebra A B] [IsScalarTower k A B]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of absolute differentials respects the cotangent
trivializations of both affine groups.

Blueprint: affine_group_schemes.hopf_cotangent
-/
theorem hopfCotangentEquiv_map (f : A →ₐc[k] B)
    (hf : ∀ a, algebraMap A B a = f a) (ω : Ω[A⁄k]) :
    hopfCotangentEquiv k B (KaehlerDifferential.map k k A B ω) =
      TensorProduct.AlgebraTensorModule.map (Algebra.linearMap A B)
        (hopfAugmentationCotangentMap k A f) (hopfCotangentEquiv k A ω) := by
  let m := TensorProduct.AlgebraTensorModule.map (Algebra.linearMap A B)
    (hopfAugmentationCotangentMap k A f)
  have heq : ((hopfCotangentEquiv k B).toLinearMap.restrictScalars A).comp
      (KaehlerDifferential.map k k A B) =
    m.comp (hopfCotangentEquiv k A).toLinearMap := by
    apply Derivation.liftKaehlerDifferential_unique
    ext a
    change hopfCotangentEquiv k B (KaehlerDifferential.map k k A B
      (KaehlerDifferential.D k A a)) = m (hopfCotangentEquiv k A (KaehlerDifferential.D k A a))
    rw [KaehlerDifferential.map_D, hf, hopfCotangentEquiv_D, hopfCotangentEquiv_D]
    have hΔ : TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := k) a) =
        Coalgebra.comul (R := k) (f a) := CoalgHomClass.map_comp_comul_apply f a
    rw [← hΔ]
    induction Coalgebra.comul (R := k) a with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, m,
        TensorProduct.AlgebraTensorModule.map_tmul, Algebra.linearMap_apply, hf,
        hopfAugmentationCotangentMap_class]
      rfl
  exact LinearMap.congr_fun heq ω

set_option backward.isDefEq.respectTransparency false in
/-- If the map on cotangent spaces at the identities is bijective, then
the comparison of the absolute differential modules is bijective.

Blueprint: affine_group_schemes.hopf_cotangent
-/
theorem bijective_mapBaseChange_of_hopfAugmentationCotangentMap (f : A →ₐc[k] B)
    (hf : ∀ a, algebraMap A B a = f a)
    (hc : Function.Bijective (hopfAugmentationCotangentMap k A f)) :
    Function.Bijective (KaehlerDifferential.mapBaseChange k A B) := by
  let C := (hopfAugmentationIdeal k A).Cotangent
  let u := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
    (hopfCotangentEquiv k A)
  let v := TensorProduct.AlgebraTensorModule.cancelBaseChange k A B B C
  let w := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
    (LinearEquiv.ofBijective (hopfAugmentationCotangentMap k A f) hc)
  let e := u.trans (v.trans (w.trans (hopfCotangentEquiv k B).symm))
  have heq : e.toLinearMap = KaehlerDifferential.mapBaseChange k A B := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro b ω
    change (hopfCotangentEquiv k B).symm
      (w (v (u (b ⊗ₜ[A] ω)))) = KaehlerDifferential.mapBaseChange k A B (b ⊗ₜ[A] ω)
    apply (hopfCotangentEquiv k B).injective
    rw [LinearEquiv.apply_symm_apply, KaehlerDifferential.mapBaseChange_tmul, map_smul,
      hopfCotangentEquiv_map k A f hf]
    change w (v (b ⊗ₜ[A] hopfCotangentEquiv k A ω)) = _
    generalize hopfCotangentEquiv k A ω = z
    induction z with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, smul_add, hx, hy]
    | tmul a x =>
      simp only [v, w, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
        LinearEquiv.ofBijective_apply, TensorProduct.AlgebraTensorModule.map_tmul,
        Algebra.linearMap_apply, TensorProduct.smul_tmul', smul_eq_mul, Algebra.smul_def, mul_comm]
  rw [← heq]
  exact e.bijective

end Naturality

section Derivations

variable [Algebra A k] [IsScalarTower k A k]

/-- Derivations into the field are dual to the cotangent space at the
identity, via the given coefficient action on the field.

Blueprint: affine_group_schemes.hopf_cotangent
-/
def hopfDerivationEquivDualCotangent :
    Derivation k A k ≃ₗ[k] Module.Dual k (hopfAugmentationIdeal k A).Cotangent :=
  ((KaehlerDifferential.linearMapEquivDerivation (M := k) k A).symm.trans
    ((LinearEquiv.congrLeft k A (hopfCotangentEquiv k A)).trans
      (LinearMap.liftBaseChangeEquiv A).symm)).restrictScalars k

private theorem hopfDerivationEquivDualCotangent_apply (d : Derivation k A k)
    (x : (hopfAugmentationIdeal k A).Cotangent) :
    hopfDerivationEquivDualCotangent k A d x =
      d.liftKaehlerDifferential ((hopfCotangentEquiv k A).symm ((1 : A) ⊗ₜ[k] x)) :=
  rfl

variable {B : Type*} [CommRing B] [HopfAlgebra k B] [Algebra A B] [IsScalarTower k A B]
  [Algebra B k] [IsScalarTower k B k] [IsScalarTower A B k]

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition on derivations is the dual of the map on identity
cotangent spaces.

Blueprint: affine_group_schemes.hopf_cotangent
-/
theorem hopfDerivationEquivDualCotangent_comp (f : A →ₐc[k] B)
    (hf : ∀ a, algebraMap A B a = f a) (d : Derivation k B k) :
    hopfDerivationEquivDualCotangent k A (d.compAlgebraMap A) =
      (hopfAugmentationCotangentMap k A f).dualMap (hopfDerivationEquivDualCotangent k B d) := by
  apply LinearMap.ext
  intro x
  rw [hopfDerivationEquivDualCotangent_apply]
  change (d.compAlgebraMap A).liftKaehlerDifferential
      ((hopfCotangentEquiv k A).symm ((1 : A) ⊗ₜ[k] x)) =
    hopfDerivationEquivDualCotangent k B d (hopfAugmentationCotangentMap k A f x)
  rw [hopfDerivationEquivDualCotangent_apply]
  have hl : (d.compAlgebraMap A).liftKaehlerDifferential =
      (d.liftKaehlerDifferential.restrictScalars A).comp (KaehlerDifferential.map k k A B) := by
    apply Derivation.liftKaehlerDifferential_unique
    ext a
    change (d.compAlgebraMap A).liftKaehlerDifferential (KaehlerDifferential.D k A a) =
      d.liftKaehlerDifferential (KaehlerDifferential.map k k A B (KaehlerDifferential.D k A a))
    rw [Derivation.liftKaehlerDifferential_comp_D, KaehlerDifferential.map_D,
      Derivation.liftKaehlerDifferential_comp_D]
    rfl
  let ω := (hopfCotangentEquiv k A).symm ((1 : A) ⊗ₜ[k] x)
  have hω : KaehlerDifferential.map k k A B ω =
      (hopfCotangentEquiv k B).symm ((1 : B) ⊗ₜ[k] hopfAugmentationCotangentMap k A f x) := by
    apply (hopfCotangentEquiv k B).injective
    simp [hopfCotangentEquiv_map k A f hf, ω]
  exact (LinearMap.congr_fun hl ω).trans (congrArg d.liftKaehlerDifferential hω)

/-- Bijectivity on derivations into the ground field gives formal étaleness
of a Hopf algebra morphism whose target is formally smooth over the field.

Blueprint: affine_group_schemes.hopf_cotangent
-/
theorem formallyEtale_of_bijective_hopfDerivation_comap [FormallySmooth k B]
    (f : A →ₐc[k] B) (hf : ∀ a, algebraMap A B a = f a)
    (h : Function.Bijective (fun d : Derivation k B k ↦ d.compAlgebraMap A)) :
    FormallyEtale A B := by
  apply formallyEtale_of_bijective_mapBaseChange k A B
  apply bijective_mapBaseChange_of_hopfAugmentationCotangentMap k A f hf
  apply LinearMap.dualMap_bijective_iff.mp
  let u := hopfDerivationEquivDualCotangent k A
  let v := hopfDerivationEquivDualCotangent k B
  have heq : (hopfAugmentationCotangentMap k A f).dualMap =
      fun l ↦ u ((v.symm l).compAlgebraMap A) := by
    funext l
    have hv := (hopfDerivationEquivDualCotangent_comp k A f hf (v.symm l)).symm
    change (hopfAugmentationCotangentMap k A f).dualMap (v (v.symm l)) = _ at hv
    rw [v.apply_symm_apply] at hv
    exact hv
  rw [heq]
  exact u.bijective.comp (h.comp v.symm.bijective)

end Derivations

end Langlands.AlgebraicGeometry

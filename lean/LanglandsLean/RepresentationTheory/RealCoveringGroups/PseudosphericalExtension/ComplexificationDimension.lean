import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedMatrixRepresentation
import Mathlib.RingTheory.Ideal.CotangentBaseChange
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity

/-!
# Tangent dimension and complexification of affine groups

## Knowledge base

The geometric prerequisites of Proposition 5.2.
-/

section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite
open Langlands.AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "C" => CommRingCat.of ℂ
local notation "S" => Spec R
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

set_option backward.isDefEq.respectTransparency false in
/-- For an affine real scheme, the complexification is the spectrum of
the scalar extension of its coordinate algebra. The isomorphism
commutes with both projections. -/
theorem exists_complexificationIsoSpec
    (X : Over S) [IsAffine X.left] :
    let A := (Γ(X.left, ⊤) : Type)
    letI : Algebra ℝ A := AlgHomPointsPresheaf.gammaAlgebra R X
    let B := ℂ ⊗[ℝ] A
    ∃ e : ((Over.pullback b).obj X).left ≅ Spec (.of B),
      e.hom ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom : ℂ →+* B)) =
        ((Over.pullback b).obj X).hom ∧
      e.hom ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight.toRingHom : A →+* B)) =
        pullback.fst X.hom b ≫ X.left.isoSpec.hom := by
  let f := X.hom
  let A := (Γ(X.left, ⊤) : Type)
  let : Algebra ℝ A := AlgHomPointsPresheaf.gammaAlgebra R X
  let B := ℂ ⊗[ℝ] A
  let f' := Spec.map (CommRingCat.ofHom (algebraMap ℝ A))
  have h : X.left.isoSpec.inv ≫ f = f' := by
    change X.left.isoSpec.inv ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℝ A))
    rw [← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  let k := pullback.map f b f' b X.left.isoSpec.hom (𝟙 _) (𝟙 _)
    (by rw [← h, Iso.hom_inv_id_assoc, Category.comp_id]) (by simp)
  let e : pullback f b ≅ Spec (.of B) :=
    asIso k ≪≫ pullbackSymmetry f' b ≪≫ pullbackSpecIso ℝ ℂ A
  refine ⟨e, ?_, ?_⟩
  · change e.hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : ℂ →+* B)) = pullback.snd f b
    simp [e, k, f']
  · change e.hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight.toRingHom : A →+* B)) =
      pullback.fst f b ≫ X.left.isoSpec.hom
    simp [e, k, f']

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism of spectra over a field yields the contravariant
isomorphism of the corresponding algebras. -/
def algebraEquivOfSpecIso
    {k A B : Type} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (e : Spec (.of A) ≅ Spec (.of B))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k B)) =
      Spec.map (CommRingCat.ofHom (algebraMap k A))) : B ≃ₐ[k] A := by
  let f : CommRingCat.of B ⟶ CommRingCat.of A := Spec.preimage e.hom
  let g : CommRingCat.of A ⟶ CommRingCat.of B := Spec.preimage e.inv
  have hfg : f ≫ g = 𝟙 _ := by
    apply Spec.map_injective
    simp [f, g, Spec.map_comp]
  have hgf : g ≫ f = 𝟙 _ := by
    apply Spec.map_injective
    simp [f, g, Spec.map_comp]
  have hcomm : CommRingCat.ofHom (algebraMap k B) ≫ f =
      CommRingCat.ofHom (algebraMap k A) := by
    apply Spec.map_injective
    simpa only [Spec.map_comp, f, Spec.map_preimage] using he
  let F : B →ₐ[k] A :=
    { __ := f.hom
      commutes' := fun c ↦ congrArg (fun l : CommRingCat.of k ⟶ CommRingCat.of A ↦ l c) hcomm }
  have hleft : Function.LeftInverse g F :=
    fun x ↦ congrArg (fun l : CommRingCat.of B ⟶ CommRingCat.of B ↦ l x) hfg
  have hright : Function.RightInverse g F :=
    fun x ↦ congrArg (fun l : CommRingCat.of A ⟶ CommRingCat.of A ↦ l x) hgf
  exact AlgEquiv.ofBijective F ⟨hleft.injective, hright.surjective⟩

/-- The algebra isomorphism induced by a spectral isomorphism recovers
the given scheme morphism on taking spectra. -/
theorem spec_map_algebraEquivOfSpecIso
    {k A B : Type} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (e : Spec (.of A) ≅ Spec (.of B))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k B)) =
      Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    Spec.map (CommRingCat.ofHom (algebraEquivOfSpecIso e he).toRingHom) = e.hom :=
  Spec.map_preimage e.hom

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite
open Langlands.AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "C" => CommRingCat.of ℂ
local notation "S" => Spec R
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

private local instance complexifiedAffinePointOver (G : Grp (Over S)) : G.X.left.Over S := ⟨G.X.hom⟩
private local instance complexifiedAffinePointGrp (G : Grp (Over S)) : GrpObj (G.X.left.asOver S) := G.grp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Evaluation at the complexification of an original real point is
the scalar extension of the original real evaluation. -/
theorem complexifiedAffinePoint_eq_spec_map
    (G : Grp (Over S)) [IsAffine G.X.left]
    (p : specOver ℝ ℝ ⟶ G.X) :
    let A := (Γ(G.X.left, ⊤) : Type)
    letI : Algebra ℝ A := AlgHomPointsPresheaf.gammaAlgebra R G.X
    let B := ℂ ⊗[ℝ] A
    ∀ (e : ((Over.pullback b).obj G.X).left ≅ Spec (.of B)),
      e.hom ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom : ℂ →+* B)) =
        ((Over.pullback b).obj G.X).hom →
      e.hom ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight.toRingHom : A →+* B)) =
        pullback.fst G.X.hom b ≫ G.X.left.isoSpec.hom →
      (realPointComplexificationHom G p).left ≫ e.hom =
        Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.rid ℝ ℂ ℂ).toRingHom.comp
          (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) (pointAlgHom G.X.left p)).toRingHom)) := by
  intro A B e hL hR
  let : Algebra ℝ A := AlgHomPointsPresheaf.gammaAlgebra R G.X
  let q := realPointComplexificationHom G p
  let r : CommRingCat.of B ⟶ C := Spec.preimage (q.left ≫ e.hom)
  let a : A →ₐ[ℝ] ℝ := pointAlgHom G.X.left p
  let u := (Algebra.TensorProduct.rid ℝ ℂ ℂ).toRingHom.comp
    (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) a).toRingHom
  let l : C ⟶ CommRingCat.of B := CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let j : CommRingCat.of A ⟶ CommRingCat.of B :=
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  have hpL : l ≫ r = 𝟙 C := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, show Spec.map r = q.left ≫ e.hom from Spec.map_preimage _,
      Category.assoc, show e.hom ≫ Spec.map l = ((Over.pullback b).obj G.X).hom from hL]
    exact Over.w q
  have hpA : p.left ≫ G.X.left.isoSpec.hom = Spec.map (CommRingCat.ofHom a.toRingHom) := by
    change p.left ≫ G.X.left.isoSpec.hom =
      Spec.map (p.left.appTop ≫ (Scheme.ΓSpecIso R).hom)
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_hom, Scheme.isoSpec_hom_naturality]
  have hpR : j ≫ r = CommRingCat.ofHom a.toRingHom ≫ CommRingCat.ofHom (algebraMap ℝ ℂ) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, show Spec.map r = q.left ≫ e.hom from Spec.map_preimage _,
      Category.assoc, show e.hom ≫ Spec.map j = pullback.fst G.X.hom b ≫ G.X.left.isoSpec.hom from hR,
      ← Category.assoc]
    let z : Spec C ⟶ ((Over.pullback b).obj G.X).left :=
      (pointOfComplexification G.X (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p)).left
    have hz : (q.left : Spec C ⟶ ((Over.pullback b).obj G.X).left) = z :=
      complexPointMulEquiv_left_eq_pointOfComplexification G (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p)
    have hf : z ≫ pullback.fst G.X.hom b = b ≫ p.left :=
      pointOfComplexification_fst G.X (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p)
    change ((q.left : Spec C ⟶ ((Over.pullback b).obj G.X).left) ≫ pullback.fst G.X.hom b) ≫
      G.X.left.isoSpec.hom = _
    rw [hz, hf, Category.assoc, hpA]
  have hr : r.hom = u := by
    apply Algebra.TensorProduct.ringHom_ext
    · ext c
      have h := congrArg (fun f : C ⟶ C ↦ f c) hpL
      change r.hom (l c) = c at h
      change r.hom (l c) = u (l c)
      rw [h]
      change c = (Algebra.TensorProduct.rid ℝ ℂ ℂ)
        ((Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) a) (c ⊗ₜ[ℝ] (1 : A)))
      simp
    · ext x
      have h := congrArg (fun f : CommRingCat.of A ⟶ C ↦ f x) hpR
      change r.hom (j x) = algebraMap ℝ ℂ (a x) at h
      change r.hom (j x) = u (j x)
      rw [h]
      change _ = (Algebra.TensorProduct.rid ℝ ℂ ℂ)
        ((Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) a) ((1 : ℂ) ⊗ₜ[ℝ] x))
      simp [Algebra.smul_def]
  change q.left ≫ e.hom = Spec.map (CommRingCat.ofHom u)
  rw [← Spec.map_preimage (q.left ≫ e.hom)]
  exact congrArg Spec.map (CommRingCat.hom_ext hr)

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

namespace Langlands.RealCoveringGroups

section Derivations

variable (k A : Type*) [Field k] [CommRing A] [Algebra k A]
  [Algebra A k] [IsScalarTower k A k]

private abbrev augmentation : A →ₐ[k] k := IsScalarTower.toAlgHom k A k
private abbrev augmentationIdeal : Ideal A := RingHom.ker (augmentation k A).toRingHom

private def augmentationIdealPart : A →ₗ[k] augmentationIdeal k A where
  toFun a := ⟨a - algebraMap k A (augmentation k A a), by
    change augmentation k A (a - algebraMap k A (augmentation k A a)) = 0
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]⟩
  map_add' a b := by
    apply Subtype.ext
    change a + b - algebraMap k A (augmentation k A (a + b)) =
      (a - algebraMap k A (augmentation k A a)) + (b - algebraMap k A (augmentation k A b))
    simp only [map_add]
    abel
  map_smul' c a := by
    apply Subtype.ext
    change c • a - algebraMap k A (augmentation k A (c • a)) =
      c • (a - algebraMap k A (augmentation k A a))
    rw [map_smul, smul_sub]
    exact congrArg (fun z ↦ c • a - z) ((Algebra.linearMap k A).map_smul c (augmentation k A a))

private theorem augmentationIdealPart_mul (a b : A) :
    (augmentationIdealPart k A (a * b) : A) =
      (augmentationIdealPart k A a : A) * (augmentationIdealPart k A b : A) +
      augmentation k A a • (augmentationIdealPart k A b : A) +
      augmentation k A b • (augmentationIdealPart k A a : A) := by
  simp only [augmentationIdealPart, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Algebra.smul_def]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Derivations to the ground field via an augmentation are the linear
dual of the quotient of the augmentation ideal by its square. -/
def augmentationDerivationEquivDualCotangent :
    Derivation k A k ≃ₗ[k] Module.Dual k (augmentationIdeal k A).Cotangent := by
  let I := augmentationIdeal k A
  let q := I.toCotangent.restrictScalars k
  let p := augmentationIdealPart k A
  let F (d : Derivation k A k) : Module.Dual k I.Cotangent :=
    Ideal.Cotangent.lift (d.toLinearMap.comp (I.subtype.restrictScalars k)) (by
      intro x y
      change d ((x : A) * (y : A)) = 0
      rw [d.leibniz, Algebra.smul_def, Algebra.smul_def,
        show algebraMap A k x = 0 from x.property, show algebraMap A k y = 0 from y.property,
        zero_mul, zero_mul, add_zero])
  let G (f : Module.Dual k I.Cotangent) : Derivation k A k :=
    Derivation.mk' (f.comp (q.comp p)) (by
      intro a b
      change f (q (p (a * b))) = a • f (q (p b)) + b • f (q (p a))
      have h : p (a * b) =
          p a * p b + augmentation k A a • p b + augmentation k A b • p a :=
        Subtype.ext (augmentationIdealPart_mul k A a b)
      have hz : q (p a * p b) = 0 := (I.toCotangent_eq_zero _).mpr (by
        rw [pow_two]
        exact Ideal.mul_mem_mul (p a).property (p b).property)
      rw [h]
      simp only [map_add, map_smul, hz, zero_add]
      simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
      rfl)
  have hF (d : Derivation k A k) (x : I) : F d (q x) = d x := rfl
  have hG (f : Module.Dual k I.Cotangent) (a : A) : G f a = f (q (p a)) := rfl
  refine
    { toFun := F
      invFun := G
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_
      map_smul' := ?_ }
  · intro d e
    ext z
    obtain ⟨x, rfl⟩ := I.toCotangent_surjective z
    change F (d + e) (q x) = F d (q x) + F e (q x)
    rw [hF, hF, hF]
    rfl
  · intro c d
    ext z
    obtain ⟨x, rfl⟩ := I.toCotangent_surjective z
    change F (c • d) (q x) = c • F d (q x)
    rw [hF, hF]
    rfl
  · intro d
    ext a
    rw [hG, hF]
    change d (a - algebraMap k A (augmentation k A a)) = d a
    rw [map_sub, d.map_algebraMap, sub_zero]
  · intro f
    ext z
    obtain ⟨x, rfl⟩ := I.toCotangent_surjective z
    change F (G f) (q x) = f (q x)
    rw [hF, hG]
    apply congrArg (fun v : I ↦ f (q v))
    apply Subtype.ext
    change (x : A) - algebraMap k A (augmentation k A x) = x
    rw [show augmentation k A x = 0 from x.property, map_zero, sub_zero]

end Derivations

open scoped TensorProduct

variable {k K A B : Type*} [Field k] [Field K] [Algebra k K]
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- Isomorphic augmented scalar extensions have augmentation cotangent
spaces of equal dimension over the original field. -/
theorem finrank_augmentationCotangent_eq_of_baseChange
    (a : A →ₐ[k] k) (b : B →ₐ[k] k)
    (e : (K ⊗[k] A) ≃ₐ[K] (K ⊗[k] B))
    (he : ∀ z, (Algebra.TensorProduct.map (AlgHom.id k K) b) (e z) =
      (Algebra.TensorProduct.map (AlgHom.id k K) a) z) :
    Module.finrank k (RingHom.ker a.toRingHom).Cotangent =
      Module.finrank k (RingHom.ker b.toRingHom).Cotangent := by
  let I := RingHom.ker a.toRingHom
  let J := RingHom.ker b.toRingHom
  let I' := I.map (Algebra.TensorProduct.includeRight.toRingHom : A →+* K ⊗[k] A)
  let J' := J.map (Algebra.TensorProduct.includeRight.toRingHom : B →+* K ⊗[k] B)
  have hi : RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k K) a).toRingHom = I' :=
    Algebra.TensorProduct.lTensor_ker a (fun x ↦ ⟨algebraMap k A x, by simp⟩)
  have hj : RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k K) b).toRingHom = J' :=
    Algebra.TensorProduct.lTensor_ker b (fun x ↦ ⟨algebraMap k B x, by simp⟩)
  have hf : I' ≤ J'.comap e.toAlgHom := by
    intro z hz
    change e z ∈ J'
    rw [← hj]
    change (Algebra.TensorProduct.map (AlgHom.id k K) b) (e z) = 0
    rw [he z]
    exact (show z ∈ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k K) a).toRingHom
      by rwa [hi])
  have hg : J' ≤ I'.comap e.symm.toAlgHom := by
    intro z hz
    change e.symm z ∈ I'
    rw [← hi]
    change (Algebra.TensorProduct.map (AlgHom.id k K) a) (e.symm z) = 0
    rw [← he (e.symm z), e.apply_symm_apply]
    exact (show z ∈ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k K) b).toRingHom
      by rwa [hj])
  let F₁ := Ideal.mapCotangent I' J' e.toAlgHom hf
  let G₁ := Ideal.mapCotangent J' I' e.symm.toAlgHom hg
  let E : I'.Cotangent ≃ₗ[K] J'.Cotangent :=
    { __ := F₁
      invFun := G₁
      left_inv := by
        intro z
        change G₁ (F₁ z) = z
        obtain ⟨x, rfl⟩ := I'.toCotangent_surjective z
        dsimp only [F₁, G₁]
        rw [Ideal.mapCotangent_toCotangent, Ideal.mapCotangent_toCotangent]
        apply congrArg I'.toCotangent
        exact Subtype.ext (e.symm_apply_apply (x : K ⊗[k] A))
      right_inv := by
        intro z
        change F₁ (G₁ z) = z
        obtain ⟨y, rfl⟩ := J'.toCotangent_surjective z
        dsimp only [F₁, G₁]
        rw [Ideal.mapCotangent_toCotangent, Ideal.mapCotangent_toCotangent]
        apply congrArg J'.toCotangent
        exact Subtype.ext (e.apply_symm_apply (y : K ⊗[k] B)) }
  let F := (I.tensorCotangentEquiv k K).trans (E.trans (J.tensorCotangentEquiv k K).symm)
  have h := F.finrank_eq
  rw [Module.finrank_baseChange, Module.finrank_baseChange] at h
  exact h

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "C" => CommRingCat.of ℂ
local notation "S" => Spec R
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicitySmooth originalRealLieSimplicityTopology originalRealLieSimplicityCharts
  originalRealLieSimplicityLieGroup originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityFinite

private theorem realPointsDimension_eq_finrank_augmentationCotangent
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] :
    let A := (Γ(G.X.left, ⊤) : Type)
    letI : Algebra ℝ A := AlgHomPointsPresheaf.gammaAlgebra R G.X
    Module.finrank ℝ (RingHom.ker (pointAlgHom G.X.left (1 : pt ⟶ G.X)).toRingHom).Cotangent =
      realPointsDimension G.X.left := by
  intro A
  let : Algebra ℝ A := AlgHomPointsPresheaf.gammaAlgebra R G.X
  let a := pointAlgHom G.X.left (1 : pt ⟶ G.X)
  let : Algebra A ℝ := a.toRingHom.toAlgebra
  let : IsScalarTower ℝ A ℝ := IsScalarTower.of_algebraMap_eq' a.comp_algebraMap.symm
  let f := (realPointTangentDerivationEquiv G.X.left).trans
    (augmentationDerivationEquivDualCotangent ℝ A)
  have h := f.finrank_eq
  rw [Subspace.dual_finrank_eq] at h
  change Module.finrank ℝ (Model G) =
    Module.finrank ℝ (RingHom.ker a.toRingHom).Cotangent at h
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Smooth affine real groups with isomorphic complexifications have
real-point Lie algebras of the same real dimension. -/
theorem realPointsDimension_eq_of_complexification_iso
    (G H : Grp (Over S)) [IsAffine G.X.left] [IsAffine H.X.left] [Smooth G.X.hom] [Smooth H.X.hom]
    (e : ((Over.pullback b).mapGrp.obj G) ≅ ((Over.pullback b).mapGrp.obj H)) :
    realPointsDimension G.X.left = realPointsDimension H.X.left := by
  let A := (Γ(G.X.left, ⊤) : Type)
  let B := (Γ(H.X.left, ⊤) : Type)
  let : Algebra ℝ A := AlgHomPointsPresheaf.gammaAlgebra R G.X
  let : Algebra ℝ B := AlgHomPointsPresheaf.gammaAlgebra R H.X
  let a : A →ₐ[ℝ] ℝ := pointAlgHom G.X.left (1 : pt ⟶ G.X)
  let c : B →ₐ[ℝ] ℝ := pointAlgHom H.X.left (1 : pt ⟶ H.X)
  obtain ⟨j, jL, jR⟩ := exists_complexificationIsoSpec G.X
  obtain ⟨k, kL, kR⟩ := exists_complexificationIsoSpec H.X
  let f : ((Over.pullback b).obj G.X).left ≅ ((Over.pullback b).obj H.X).left :=
    (((Grp.forget _) ⋙ Over.forget (Spec C)).mapIso e)
  let t := j.symm ≪≫ f ≪≫ k
  have ht : t.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℂ ⊗[ℝ] B))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℂ ⊗[ℝ] A))) := by
    change j.inv ≫ f.hom ≫ k.hom ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : ℂ →+* ℂ ⊗[ℝ] B)) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : ℂ →+* ℂ ⊗[ℝ] A))
    rw [kL, show f.hom ≫ ((Over.pullback b).obj H.X).hom =
      ((Over.pullback b).obj G.X).hom from e.hom.hom.hom.w, ← jL, Iso.inv_hom_id_assoc]
  let u := algebraEquivOfSpecIso t ht
  let red := (Algebra.TensorProduct.rid ℝ ℂ ℂ)
  let aC := Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) a
  let cC := Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) c
  have hGA : (realPointComplexificationHom G 1).left ≫ j.hom =
      Spec.map (CommRingCat.ofHom (red.toRingHom.comp aC.toRingHom)) :=
    complexifiedAffinePoint_eq_spec_map G 1 j jL jR
  have hHB : (realPointComplexificationHom H 1).left ≫ k.hom =
      Spec.map (CommRingCat.ofHom (red.toRingHom.comp cC.toRingHom)) :=
    complexifiedAffinePoint_eq_spec_map H 1 k kL kR
  have hpoint : (realPointComplexificationHom G 1).left ≫ f.hom =
      (realPointComplexificationHom H 1).left := by
    rw [map_one, map_one]
    exact congrArg Over.Hom.left (MonObj.one_comp e.hom.hom.hom)
  have haug : ∀ x, aC (u x) = cC x := by
    have h :
        (CommRingCat.ofHom u.toRingHom) ≫ (CommRingCat.ofHom (red.toRingHom.comp aC.toRingHom)) =
          CommRingCat.ofHom (red.toRingHom.comp cC.toRingHom) := by
      apply Spec.map_injective
      rw [Spec.map_comp, show Spec.map (CommRingCat.ofHom u.toRingHom) = t.hom from
        spec_map_algebraEquivOfSpecIso t ht, ← hGA, ← hHB]
      change ((realPointComplexificationHom G 1).left ≫ j.hom) ≫ j.inv ≫ f.hom ≫ k.hom =
        (realPointComplexificationHom H 1).left ≫ k.hom
      rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, hpoint]
    intro x
    exact red.injective (congrArg (fun z : CommRingCat.of (ℂ ⊗[ℝ] B) ⟶ C ↦ z x) h)
  have hdim := finrank_augmentationCotangent_eq_of_baseChange c a u haug
  rw [realPointsDimension_eq_finrank_augmentationCotangent H,
    realPointsDimension_eq_finrank_augmentationCotangent G] at hdim
  exact hdim.symm

end Langlands.RealCoveringGroups

end
end


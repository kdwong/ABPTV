import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteTypeSets

/-! # The irreducible correspondence for the compact normalizer

Home node: `unitary_shimura.normalizer_type_correspondence`.
For the split Cartan subgroup `A`, set `M = A ∩ K` and `N = K ∩ N_G(A)`.
An irreducible complex representation of `M` with an extension to `K`
determines the tensor and covariant multiplicity bijection of ABPTV Lemma 10.2.
-/

noncomputable section

open CategoryTheory Representation
open scoped MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {G : Type*} [Group G] {F : Type} [AddCommGroup F] [Module ℂ F]
  {A K : Subgroup G}

local notation "M" => A ⊓ K
local notation "N" => K ⊓ Subgroup.normalizer (A : Set G)
local notation "D" => A.subgroupOf (K ⊓ Subgroup.normalizer (A : Set G))
local notation "W" => ↥N ⧸ D
local notation "iM" => Subgroup.inclusion (inf_le_right : M ≤ K)
local notation "jM" =>
  (compactCartanNormalizerInclusion A K).comp (MulEquiv.subgroupCongr (inf_comm A K)).toMonoidHom
local notation "μN" => compactNormalizerTypeRestriction A K

/-- The irreducible representations of the compact normalizer whose
restriction contains the given Cartan representation. -/
def normalizerRepresentationsContaining (δ : Representation ℂ ↥M F) :
    ObjectProperty (FDRep ℂ ↥N) := fun τ ↦
  IsIrreducible τ.ρ ∧ ∃ f : IntertwiningMap δ (τ.ρ.comp jM), Function.Injective f

/-- The isomorphism classes of irreducible compact normalizer representations
whose restrictions contain the given Cartan type.

Blueprint: unitary_shimura.normalizer_type_correspondence
-/
def NormalizerType (δ : Representation ℂ ↥M F) :=
  Quotient (isIsomorphicSetoid (normalizerRepresentationsContaining δ).FullSubcategory)

private def denominatorEquiv : D ≃* ↥M :=
  (normalizerCartanIntersectionEquiv A K).trans (MulEquiv.subgroupCongr (inf_comm K A))

variable {δ : Representation ℂ ↥(A ⊓ K) F} {μ₀ : Representation ℂ K F}
  (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)) = δ)

/-- The covariant multiplicity space for the actual Cartan intersection
is the space of intertwiners from the inducing type to the restriction.

Blueprint: unitary_shimura.normalizer_type_correspondence
-/
def compactNormalizerMultiplicityEquivHom {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ ↥N V) :
    NormalizerMultiplicity D (μN μ₀) τ ≃ₗ[ℂ] IntertwiningMap δ (τ.comp jM) :=
  (normalizerMultiplicityEquivHom D (μN μ₀) τ).trans
    { toFun := fun f ↦
        { toLinearMap := f.toLinearMap
          isIntertwining' := fun m ↦ by
            rw [← hδ]
            exact f.isIntertwining' ((denominatorEquiv (A := A) (K := K)).symm m) }
      invFun := fun f ↦
        { toLinearMap := f.toLinearMap
          isIntertwining' := fun d ↦ by
            let m := denominatorEquiv (A := A) (K := K) d
            change f.toLinearMap ∘ₗ (μ₀.comp iM) m = (τ.comp jM) m ∘ₗ f.toLinearMap
            rw [DFunLike.congr_fun hδ m]
            exact f.isIntertwining' m }
      left_inv := fun f ↦ by ext v; rfl
      right_inv := fun f ↦ by ext v; rfl
      map_add' := fun f g ↦ by ext v; rfl
      map_smul' := fun c f ↦ by ext v; rfl }

/-- The Weyl action on the covariant space of Cartan intertwiners. -/
def compactNormalizerMultiplicityRepresentation {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ ↥N V) : Representation ℂ W (IntertwiningMap δ (τ.comp jM)) :=
  (compactNormalizerMultiplicityEquivHom hδ τ).conjRingEquiv.toMonoidHom.comp
    (normalizerMultiplicityRepresentation D (μN μ₀) τ)

/-- The class of a compact normalizer element acts by conjugation with
the target representation and the fixed extending representation.

Blueprint: unitary_shimura.normalizer_type_correspondence
-/
theorem compactNormalizerMultiplicityRepresentation_apply
    {V : Type*} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ ↥N V)
    (n : ↥N) (f : IntertwiningMap δ (τ.comp jM)) (v : F) :
    compactNormalizerMultiplicityRepresentation hδ τ (QuotientGroup.mk n) f v =
      τ n (f (μN μ₀ n⁻¹ v)) := rfl

private def multiplicityEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ ↥N V) :
    (normalizerMultiplicityRepresentation D (μN μ₀) τ).Equiv
      (compactNormalizerMultiplicityRepresentation hδ τ) := by
  let e := compactNormalizerMultiplicityEquivHom hδ τ
  refine Representation.Equiv.mk e (fun w ↦ LinearMap.ext fun f ↦ ?_)
  let ρ := normalizerMultiplicityRepresentation D (μN μ₀) τ
  change e (ρ w f) = e (ρ w (e.symm (e f)))
  rw [e.symm_apply_apply]

include hδ in
private theorem irreducible_denominator [IsIrreducible δ] :
    IsIrreducible ((μN μ₀).comp (Subgroup.subtype D)) := by
  let d := denominatorEquiv (A := A) (K := K)
  have h : (μN μ₀).comp (Subgroup.subtype D) = δ.comp d.toMonoidHom := by rw [← hδ]; rfl
  rw [h]
  exact (irreducible_comp_surjective_iff d.toMonoidHom d.surjective δ).mpr inferInstance

private def fdRepIso {H : Type*} [Group H] {σ τ : FDRep ℂ H}
    (e : Representation.Equiv σ.ρ τ.ρ) :
    σ ≅ τ :=
  (forget₂ (FDRep ℂ H) (Rep ℂ H)).preimageIso (Rep.mkIso e)

private def repEquiv {H : Type*} [Group H] {σ τ : FDRep ℂ H} (e : σ ≅ τ) :
    Representation.Equiv σ.ρ τ.ρ :=
  Representation.equivOfIso ((forget₂ (FDRep ℂ H) (Rep ℂ H)).mapIso e)

variable [Finite ↥(A ⊓ K)] [FiniteDimensional ℂ F] [IsIrreducible δ]

private theorem finite_denominator : Finite D :=
  Finite.of_equiv ↥M (denominatorEquiv (A := A) (K := K)).symm.toEquiv

/-- The evaluation map is an isomorphism of normalizer representations
for every irreducible target whose restriction contains the given type.

Blueprint: unitary_shimura.normalizer_type_correspondence
-/
def compactNormalizerEvaluationEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (τ : Representation ℂ ↥N V) [IsIrreducible τ]
    (f : IntertwiningMap δ (τ.comp jM)) (hf : Function.Injective f) :
    (normalizerTensorRepresentation D (μN μ₀)
      (compactNormalizerMultiplicityRepresentation hδ τ)).Equiv τ := by
  let := finite_denominator (A := A) (K := K)
  let := irreducible_denominator hδ
  let g := (compactNormalizerMultiplicityEquivHom hδ τ).symm f
  exact (normalizerTensorEquiv D (μN μ₀) (multiplicityEquiv hδ τ).symm).trans
    (normalizerMultiplicityEvaluationEquiv_of_finite D (μN μ₀) τ
      (normalizerMultiplicityEquivHom D (μN μ₀) τ g) hf)

/-- On pure tensors the isomorphism is evaluation.

Blueprint: unitary_shimura.normalizer_type_correspondence
-/
theorem compactNormalizerEvaluationEquiv_tmul {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (τ : Representation ℂ ↥N V) [IsIrreducible τ]
    (f : IntertwiningMap δ (τ.comp jM)) (hf : Function.Injective f)
    (a : IntertwiningMap δ (τ.comp jM)) (v : F) :
    compactNormalizerEvaluationEquiv hδ τ f hf (a ⊗ₜ[ℂ] v) = a v := rfl

private def tensorRepresentative (σ : FDRep ℂ W) (hσ : IsIrreducible σ.ρ) :
    (normalizerRepresentationsContaining δ).FullSubcategory := by
  let := finite_denominator (A := A) (K := K)
  let := irreducible_denominator hδ
  let := hσ
  let : Nontrivial (Representation.asModule σ.ρ) := IsSimpleModule.nontrivial ℂ[W] _
  let : Nontrivial σ := (Representation.asModuleEquiv σ.ρ).symm.toEquiv.nontrivial
  let τ := normalizerTensorRepresentation D (μN μ₀) σ.ρ
  refine ⟨FDRep.of τ, normalizerTensorRepresentation_irreducible D (μN μ₀) σ.ρ, ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : σ)
  exact ⟨compactNormalizerMultiplicityEquivHom hδ τ (normalizerTensorUnit D (μN μ₀) σ.ρ v),
    normalizerTensorTypeEmbedding_injective D (μN μ₀) σ.ρ hv⟩

private def multiplicityType (τ : (normalizerRepresentationsContaining δ).FullSubcategory) :
    WeylType A K := by
  let := finite_denominator (A := A) (K := K)
  let := irreducible_denominator hδ
  let := τ.property.1
  let σ := compactNormalizerMultiplicityRepresentation hδ τ.obj.ρ
  refine weylTypeMk A K (FDRep.of σ) ?_
  obtain ⟨f, hf⟩ := τ.property.2
  let g := (compactNormalizerMultiplicityEquivHom hδ τ.obj.ρ).symm f
  have hi := normalizerMultiplicity_irreducible_of_contains D (μN μ₀) τ.obj.ρ
    (normalizerMultiplicityEquivHom D (μN μ₀) τ.obj.ρ g) hf
  let := hi
  exact irreducible_of_representationEquiv (multiplicityEquiv hδ τ.obj.ρ).symm

/-- Tensoring with the extending compact type and taking covariant
Cartan multiplicities induce inverse bijections on the classes of
irreducible representations in ABPTV Lemma 10.2.

Blueprint: unitary_shimura.normalizer_type_correspondence
-/
def compactNormalizerTypeEquiv : WeylType A K ≃ NormalizerType δ where
  toFun := Quotient.lift (fun σ ↦ Quotient.mk _ (tensorRepresentative hδ σ.obj σ.property))
    (by
      rintro σ σ' ⟨e⟩
      let e' := repEquiv ((ObjectProperty.ι _).mapIso e)
      apply Quotient.sound
      exact ⟨ObjectProperty.isoMk _ (fdRepIso (normalizerTensorEquiv D (μN μ₀) e'))⟩)
  invFun := Quotient.lift (multiplicityType hδ) (by
    rintro τ τ' ⟨e⟩
    apply Quotient.sound
    let e' := repEquiv ((normalizerRepresentationsContaining δ).ι.mapIso e)
    exact ⟨ObjectProperty.isoMk _ (fdRepIso ((multiplicityEquiv hδ τ.obj.ρ).symm.trans
      ((normalizerMultiplicityEquiv D (μN μ₀) e').trans (multiplicityEquiv hδ τ'.obj.ρ))))⟩)
  left_inv := by
    intro σ
    induction σ using Quotient.ind with
    | _ σ =>
      let := finite_denominator (A := A) (K := K)
      let := irreducible_denominator hδ
      apply Quotient.sound
      exact ⟨ObjectProperty.isoMk _ (fdRepIso
        ((normalizerTensorUnitEquiv D (μN μ₀) σ.obj.ρ).trans
          (multiplicityEquiv hδ (normalizerTensorRepresentation D (μN μ₀) σ.obj.ρ))).symm)⟩
  right_inv := by
    intro τ
    induction τ using Quotient.ind with
    | _ τ =>
      let := τ.property.1
      obtain ⟨f, hf⟩ := τ.property.2
      apply Quotient.sound
      exact ⟨ObjectProperty.isoMk _ (fdRepIso (compactNormalizerEvaluationEquiv hδ τ.obj.ρ f hf))⟩

section WeylTransport

variable {G' : Type*} [Group G'] {A' K' : Subgroup G'}

local notation "W'" =>
  ↥(K' ⊓ Subgroup.normalizer (A' : Set G')) ⧸
    A'.subgroupOf (K' ⊓ Subgroup.normalizer (A' : Set G'))

private def weylTypePullback (q : W ≃* W') : WeylType A' K' → WeylType A K :=
  let R := Action.res (FGModuleCat ℂ) q.toMonoidHom
  Quotient.lift (fun σ ↦ weylTypeMk A K (R.obj σ.obj)
    ((irreducible_comp_surjective_iff q.toMonoidHom q.surjective σ.obj.ρ).mpr σ.property))
    (by
      rintro σ τ ⟨e⟩
      apply Quotient.sound
      exact ⟨ObjectProperty.isoMk _ (R.mapIso ((ObjectProperty.ι _).mapIso e))⟩)

/-- An isomorphism of Weyl quotients induces a bijection on irreducible
classes by pullback. -/
def weylTypeEquivOfMulEquiv (q : W ≃* W') : WeylType A' K' ≃ WeylType A K where
  toFun := weylTypePullback q
  invFun := weylTypePullback q.symm
  left_inv := by
    intro σ
    induction σ using Quotient.ind with
    | _ σ =>
      apply Quotient.sound
      exact ⟨ObjectProperty.isoMk _ ((Action.resEquiv (FGModuleCat ℂ) q).unitIso.app σ.obj).symm⟩
  right_inv := by
    intro σ
    induction σ using Quotient.ind with
    | _ σ =>
      apply Quotient.sound
      exact ⟨ObjectProperty.isoMk _ ((Action.resEquiv (FGModuleCat ℂ) q).counitIso.app σ.obj)⟩

end WeylTransport

end Langlands.RealCoveringGroups

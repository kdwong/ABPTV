import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerCorrespondence
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RingTheory.Artinian.Module

/-! # Finite-dimensional irreducible representations of a product

The home node is `unitary_shimura.tensor_product_irreducibility`.
-/

noncomputable section

open Representation
open scoped TensorProduct MonoidAlgebra

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- An irreducible constituent of the first-factor restriction
can be used as the first factor of an external tensor realization.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_externalTensorProduct_equiv_of_finiteDimensional_irreducible
    {G H U V : Type*} [Group G] [Group H]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (δ : Representation ℂ G U) [IsIrreducible δ]
    (τ : Representation ℂ (G × H) V) [IsIrreducible τ]
    (f : IntertwiningMap δ (τ.comp (MonoidHom.inl G H))) (hf : Function.Injective f) :
    ∃ (η : FDRep ℂ H),
      IsIrreducible η.ρ ∧
      Nonempty (Representation.Equiv
        (Representation.tprod (δ.comp (MonoidHom.fst G H)) (η.ρ.comp (MonoidHom.snd G H))) τ) := by
  let p := MonoidHom.snd G H
  let S := p.ker
  let μ := δ.comp (MonoidHom.fst G H)
  let r : S →* G := (MonoidHom.fst G H).comp S.subtype
  have hr : Function.Surjective r := fun x ↦ ⟨⟨(x, 1), rfl⟩, rfl⟩
  have hμ : μ.comp S.subtype = δ.comp r := rfl
  let : IsIrreducible (μ.comp S.subtype) :=
    hμ.symm ▸ (irreducible_comp_surjective_iff r hr δ).mpr inferInstance
  let : Nontrivial δ.asModule := IsSimpleModule.nontrivial ℂ[G] δ.asModule
  let : Nontrivial U := δ.asModuleEquiv.symm.toEquiv.nontrivial
  let a : IntertwiningMap (μ.comp S.subtype) (τ.comp S.subtype) :=
    ⟨f.toLinearMap, fun x ↦ by
      have hx : MonoidHom.inl G H (r x) = (x : G × H) :=
        Prod.ext rfl x.property.symm
      change f.toLinearMap.comp (δ (r x)) = (τ (x : G × H)).comp f.toLinearMap
      rw [← hx]
      exact f.isIntertwining' (r x)⟩
  have hs : Function.Surjective
      (multiplicityEvaluation (μ.comp S.subtype) (τ.comp S.subtype)) := by
    intro v
    obtain ⟨x, hx⟩ := normalizerMultiplicityEvaluation_surjective_of_contains S μ τ a hf v
    refine ⟨TensorProduct.congr (normalizerMultiplicityEquivHom S μ τ)
      (LinearEquiv.refl ℂ U) x, ?_⟩
    exact (normalizerMultiplicityEvaluation_hom_tensor S μ τ x).trans hx
  let : IsSemisimpleModule ℂ[S] (Representation.asModule (τ.comp S.subtype)) :=
    isSemisimpleModule_of_multiplicityEvaluation_surjective _ _ hs
  let σ := normalizerMultiplicityRepresentation S μ τ
  let : FiniteDimensional ℂ (NormalizerMultiplicity S μ τ) :=
    FiniteDimensional.of_injective (Representation.invariants ((linHom μ τ).comp S.subtype)).subtype
      Subtype.val_injective
  let ev := normalizerMultiplicityEvaluationEquiv S μ τ a hf
  let : IsIrreducible (normalizerTensorRepresentation S μ σ) :=
    irreducible_of_representationEquiv ev
  let : IsIrreducible σ := quotient_irreducible_of_normalizerTensor S μ σ
  let e : (G × H) ⧸ S ≃* H :=
    QuotientGroup.quotientKerEquivOfRightInverse p (fun y ↦ (1, y)) (fun _ ↦ rfl)
  let σH := σ.comp e.symm.toMonoidHom
  let : IsIrreducible σH :=
    (irreducible_comp_surjective_iff e.symm.toMonoidHom e.symm.surjective σ).mpr inferInstance
  let W := NormalizerMultiplicity S μ τ
  let W₀ := Fin (Module.finrank ℂ W) → ℂ
  let c : W ≃ₗ[ℂ] W₀ := (Module.finBasis ℂ W).equivFun
  let η : Representation ℂ H W₀ := (c.conjAlgEquiv ℂ).toMonoidHom.comp σH
  let ηe : Representation.Equiv η σH :=
    Representation.Equiv.mk c.symm (fun h ↦ by
      apply LinearMap.ext
      intro x
      change c.symm (c (σH h (c.symm x))) = _
      exact c.symm_apply_apply _)
  have hη : IsIrreducible η := irreducible_of_representationEquiv ηe
  refine ⟨FDRep.of η, hη, ⟨?_⟩⟩
  change Representation.Equiv (Representation.tprod μ (η.comp p)) τ
  refine (Representation.Equiv.mk
    ((TensorProduct.congr (LinearEquiv.refl ℂ U) c.symm).trans (TensorProduct.comm ℂ U W))
    ?_).trans ev
  intro x
  apply TensorProduct.ext
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  have hx : e.symm (p x) = QuotientGroup.mk' S x := e.symm_apply_apply (QuotientGroup.mk' S x)
  change c.symm (η (p x) v) ⊗ₜ[ℂ] μ x u =
    σ (QuotientGroup.mk' S x) (c.symm v) ⊗ₜ[ℂ] μ x u
  have hv := ηe.toIntertwiningMap.isIntertwining η σH (p x) v
  change c.symm (η (p x) v) = σ (e.symm (p x)) (c.symm v) at hv
  rw [hv, hx]

set_option backward.isDefEq.respectTransparency false in
/-- Every finite-dimensional irreducible complex representation of
a product of two groups is an external tensor of irreducible
representations of the factors.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_irreducible_externalTensorProduct_factors
    {G H : Type*} [Group G] [Group H] (τ : FDRep ℂ (G × H)) [IsIrreducible τ.ρ] :
    ∃ (δ : FDRep ℂ G) (η : FDRep ℂ H), IsIrreducible δ.ρ ∧ IsIrreducible η.ρ ∧
      Nonempty (Representation.Equiv
        (Representation.tprod (δ.ρ.comp (MonoidHom.fst G H))
          (η.ρ.comp (MonoidHom.snd G H))) τ.ρ) := by
  let ρ : Representation ℂ G τ := τ.ρ.comp (MonoidHom.inl G H)
  let : Nontrivial (Representation.asModule τ.ρ) :=
    IsSimpleModule.nontrivial ℂ[G × H] (Representation.asModule τ.ρ)
  let : Nontrivial τ := (Representation.asModuleEquiv τ.ρ).symm.toEquiv.nontrivial
  let : Nontrivial ρ.asModule := ρ.asModuleEquiv.toEquiv.nontrivial
  let : IsArtinian ℂ[G] ρ.asModule := isArtinian_of_tower ℂ inferInstance
  obtain ⟨S, hS⟩ := IsAtomic.exists_atom (Submodule ℂ[G] ρ.asModule)
  let δ := Representation.ofModule (k := ℂ) (G := G) S
  let : IsIrreducible δ := (isSimpleModule_iff_irreducible_ofModule S).mp
    (isSimpleModule_iff_isAtom.mpr hS)
  let e : δ.asModule ≃ₗ[ℂ[G]] S :=
    { δ.asModuleEquiv.toAddEquiv.trans (RestrictScalars.addEquiv ℂ ℂ[G] S) with
      map_smul' := Representation.smul_ofModule_asModule S }
  let f : IntertwiningMap δ ρ :=
    (IntertwiningMap.equivLinearMapAsModule δ ρ).symm (S.subtype.comp e.toLinearMap)
  have hf : Function.Injective f :=
    ρ.asModuleEquiv.injective.comp (S.subtype_injective.comp e.injective)
  let : FiniteDimensional ℂ (RestrictScalars ℂ ℂ[G] S) :=
    FiniteDimensional.of_injective f.toLinearMap hf
  obtain ⟨η, hη, he⟩ :=
    exists_externalTensorProduct_equiv_of_finiteDimensional_irreducible δ τ.ρ f hf
  exact ⟨FDRep.of δ, η, (show IsIrreducible δ by infer_instance), hη, he⟩

end Langlands.RealCoveringGroups

import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorGroupDecomposition
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSubrepresentationDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothRepresentationRestriction

/-! # Decomposition of a smooth irreducible representation of a product

The home node is `unitary_shimura.tensor_product_irreducibility`.
-/

noncomputable section

open Representation
open scoped TensorProduct Manifold ContDiff MonoidAlgebra

namespace Langlands.RealCoveringGroups

local instance smoothGroupDecompositionRealModule (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance smoothGroupDecompositionScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The irreducible tensor factors of a smooth finite-dimensional
irreducible product representation can be taken smooth.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_smooth_irreducible_externalTensorProduct_factors
    {E F X Y G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y]
    {I : ModelWithCorners ℝ E X} {J : ModelWithCorners ℝ F Y}
    [Group G] [TopologicalSpace G] [ChartedSpace X G]
    [Group H] [TopologicalSpace H] [ChartedSpace Y H]
    (τ : FDRep ℂ (G × H)) [IsIrreducible τ.ρ]
    (hτ : IsSmoothFiniteRepresentation (I := I.prod J) inferInstance τ.ρ) :
    ∃ (δ : FDRep ℂ G) (η : FDRep ℂ H), IsIrreducible δ.ρ ∧ IsIrreducible η.ρ ∧
      IsSmoothFiniteRepresentation (I := I) inferInstance δ.ρ ∧
      IsSmoothFiniteRepresentation (I := J) inferInstance η.ρ ∧
      Nonempty (Representation.Equiv
        (Representation.tprod (δ.ρ.comp (MonoidHom.fst G H))
          (η.ρ.comp (MonoidHom.snd G H))) τ.ρ) := by
  obtain ⟨δ, η, hδ, hη, ⟨e⟩⟩ := exists_irreducible_externalTensorProduct_factors τ
  let : IsIrreducible δ.ρ := hδ
  let : IsIrreducible η.ρ := hη
  let : Nontrivial (Representation.asModule δ.ρ) :=
    IsSimpleModule.nontrivial ℂ[G] (Representation.asModule δ.ρ)
  let : Nontrivial (Representation.asModule η.ρ) :=
    IsSimpleModule.nontrivial ℂ[H] (Representation.asModule η.ρ)
  let : Nontrivial δ := (Representation.asModuleEquiv δ.ρ).symm.toEquiv.nontrivial
  let : Nontrivial η := (Representation.asModuleEquiv η.ρ).symm.toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : δ)
  obtain ⟨w, hw⟩ := exists_ne (0 : η)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one ℂ hw
  have hi₁ : ContMDiff I (I.prod J) ∞ (MonoidHom.inl G H) :=
    contMDiff_id.prodMk contMDiff_const
  have hi₂ : ContMDiff J (I.prod J) ∞ (MonoidHom.inr G H) :=
    contMDiff_const.prodMk contMDiff_id
  let L : δ →ₗ[ℂ] τ := e.toLinearMap.comp ((TensorProduct.mk ℂ δ η).flip w)
  let R : η →ₗ[ℂ] τ := e.toLinearMap.comp (TensorProduct.mk ℂ δ η v)
  have hL : Function.Injective L := by
    intro x y h
    have hh : x ⊗ₜ[ℂ] w = y ⊗ₜ[ℂ] w := e.injective h
    have hz := congrArg (fun z : δ ⊗[ℂ] η ↦
      TensorProduct.rid ℂ δ (TensorProduct.map (LinearMap.id : δ →ₗ[ℂ] δ) g z)) hh
    simpa [hg] using hz
  have hR : Function.Injective R := by
    intro x y h
    have hh : v ⊗ₜ[ℂ] x = v ⊗ₜ[ℂ] y := e.injective h
    have hz := congrArg (fun z : δ ⊗[ℂ] η ↦
      TensorProduct.lid ℂ η (TensorProduct.map f (LinearMap.id : η →ₗ[ℂ] η) z)) hh
    simpa [hf] using hz
  refine ⟨δ, η, hδ, hη, ?_, ?_, ⟨e⟩⟩
  · apply isSmoothFiniteRepresentation_of_injective_intertwining inferInstance inferInstance
      (τ.ρ.comp (MonoidHom.inl G H)) δ.ρ (hτ.comp (MonoidHom.inl G H) hi₁) L hL
    intro x u
    change e (δ.ρ x u ⊗ₜ[ℂ] w) = τ.ρ (x, 1) (e (u ⊗ₜ[ℂ] w))
    have hh := e.toIntertwiningMap.isIntertwining _ _ (x, 1) (u ⊗ₜ[ℂ] w)
    change e (TensorProduct.map (δ.ρ x) (η.ρ 1) (u ⊗ₜ[ℂ] w)) =
      τ.ρ (x, 1) (e (u ⊗ₜ[ℂ] w)) at hh
    simpa only [TensorProduct.map_tmul, map_one, Module.End.one_apply] using hh
  · apply isSmoothFiniteRepresentation_of_injective_intertwining inferInstance inferInstance
      (τ.ρ.comp (MonoidHom.inr G H)) η.ρ (hτ.comp (MonoidHom.inr G H) hi₂) R hR
    intro x u
    change e (v ⊗ₜ[ℂ] η.ρ x u) = τ.ρ (1, x) (e (v ⊗ₜ[ℂ] u))
    have hh := e.toIntertwiningMap.isIntertwining _ _ (1, x) (v ⊗ₜ[ℂ] u)
    change e (TensorProduct.map (δ.ρ 1) (η.ρ x) (v ⊗ₜ[ℂ] u)) =
      τ.ρ (1, x) (e (v ⊗ₜ[ℂ] u)) at hh
    simpa only [TensorProduct.map_tmul, map_one, Module.End.one_apply] using hh

end Langlands.RealCoveringGroups

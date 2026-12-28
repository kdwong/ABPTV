import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianMorphism
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.SesquilinearDiagonal

/-! # Hermitian normalization on a one-dimensional space of invariant forms -/

noncomputable section

open Langlands.RealCoveringGroups Module
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {C K V W g : Type*} [Group C] [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {r : C →* K} {U : Set g} {G : ComplexAffineGroup K}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {τ : Representation ℂ K W} {d : g →ₗ⁅ℂ⁆ End ℂ W}
  {D : W ≃ₗ⋆[ℂ] (finitePart ρ.dual).toSubmodule}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1500000 in
/-- Opposite Hom dimension one implies that the invariant forms constitute a line.

Blueprint: harish_chandra.normalized_hermitian_line
-/
theorem IsHermitianDuality.form_line (h : IsHermitianDuality r U ρ σ τ d D)
    (hr : G.Dense r) (hv : G.IsRational ρ) (hw : G.IsRational τ)
    (hu : Submodule.span ℂ U = ⊤) (T : Hom ρ σ τ d) (hn : T ≠ 0)
    (ht : ∀ S : Hom ρ σ τ d, ∃! c : ℂ, S = c • T) :
    dualityForm D T ≠ 0 ∧
    ∀ B : V →ₗ⋆[ℂ] Dual ℂ V, IsInvariantSesquilinear r U ρ σ B →
      ∃! c : ℂ, B = c • dualityForm D T := by
  have h₀ : dualityForm D T ≠ 0 := by
    intro he
    apply hn
    ext v
    apply D.injective
    change D (T v) = D 0
    rw [map_zero]
    exact Subtype.ext (LinearMap.congr_fun he v)
  refine ⟨h₀,fun B hB ↦ ?_⟩
  obtain ⟨S,hS,_⟩ := h.morphism hr hv hw hu hB
  obtain ⟨c,rfl,_⟩ := ht S
  have he : B = (starRingEnd ℂ) c • dualityForm D T := by
    rw [← hS]
    refine LinearMap.ext fun v ↦ ?_
    change (D (c • T v)).val = _
    rw [map_smulₛₗ]
    rfl
  exact ⟨_,he,fun z hz ↦ smul_left_injective ℂ h₀ (hz.symm.trans he)⟩

/-- Prescribing the value one on a single diagonal gives a Hermitian form.
It is unique even among sesquilinear forms without imposed symmetry.

Blueprint: harish_chandra.normalized_hermitian_line
-/
theorem IsInvariantSesquilinear.normalized {B : V →ₗ⋆[ℂ] Dual ℂ V}
    (h : IsInvariantSesquilinear r U ρ σ B)
    (hl : ∀ A, IsInvariantSesquilinear r U ρ σ A → ∃! c : ℂ, A = c • B)
    {u : V} (hu : B u u ≠ 0) :
    let H := (B u u)⁻¹ • B
    IsInvariantSesquilinear r U ρ σ H ∧ H.IsSymm ∧ H u u = 1 ∧
      ∀ A, IsInvariantSesquilinear r U ρ σ A → A = A u u • H := by
  intro H
  have hh := h.smul (B u u)⁻¹
  have he : H u u = 1 := inv_mul_cancel₀ hu
  have ha (A) (hA : IsInvariantSesquilinear r U ρ σ A) : A = A u u • H := by
    obtain ⟨z,rfl,_⟩ := hl A hA
    unfold H
    rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_smul,mul_assoc,
      mul_inv_cancel₀ hu,mul_one]
  obtain ⟨L,hL,hl'⟩ := hh.adjoint
  change ∀ v w, L v w = (starRingEnd ℂ) (H w v) at hl'
  have h₁ := ha L hL
  rw [hl',he,map_one,one_smul] at h₁
  refine ⟨hh,⟨fun v w ↦ ?_⟩,he,ha⟩
  rw [← hl',h₁]

end Langlands.HarishChandra

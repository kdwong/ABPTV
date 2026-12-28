import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.NormalizedHermitianLine
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealDirectionsSpan
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.UnitarityOnQuotient

/-! # The invariant form obtained from a long intertwiner -/

noncomputable section

open Langlands.RealCoveringGroups Module
open scoped ComplexConjugate TensorProduct

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {C K V W L : Type*} [Group C] [Group K] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Module ℝ W] [IsScalarTower ℝ ℂ W]
  {r : C →* K} {G : ComplexAffineGroup K}
  {ρ : Representation ℂ K V} {σ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ End ℂ V}
  {τ : Representation ℂ K W} {d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ End ℂ W}

local notation "U₀" => (Set.range fun X : L ↦ (1 : ℂ) ⊗ₜ[ℝ] X)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {O : Type*} [AddCommGroup O] [Module ℂ O]
  {π : Representation ℂ K O} {γ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ End ℂ O}
  {D : O ≃ₗ⋆[ℂ] (finitePart ρ.dual).toSubmodule}

set_option maxHeartbeats 2400000 in
/-- If the opposite module realizes the Hermitian dual, the long operator
determines the form on every realization of the Langlands quotient.

Blueprint: harish_chandra.long_hermitian_form
-/
theorem IsHermitianDuality.long_hermitian_form
    (h : IsHermitianDuality r U₀ ρ σ π γ D)
    (hr : G.Dense r) (hv : G.IsRational ρ) (ho : G.IsRational π)
    (T : Hom ρ σ π γ) (hn : T ≠ 0) (ht : ∀ S : Hom ρ σ π γ, ∃! c : ℂ, S = c • T)
    (q : Hom ρ σ τ d) (hq : Function.Surjective q) (hk : ∀ v, T v = 0 ↔ q v = 0) :
    let B := dualityForm D T
    (∃ u, B u u ≠ 0) ∧ ∀ u, B u u ≠ 0 →
      let H := (B u u)⁻¹ • B
      IsInvariantSesquilinear r U₀ ρ σ H ∧ H.IsSymm ∧ H u u = 1 ∧
      (∀ v, (∀ w, H v w = 0) ↔ T v = 0) ∧
      (∀ A, IsInvariantSesquilinear r U₀ ρ σ A → A = A u u • H) ∧
      (∃! F : W →ₗ⋆[ℂ] Dual ℂ W, IsInvariantHermitianForm (τ.comp r) (realLieAction d) F ∧
        F.Nondegenerate ∧ ∀ v w, F (q v) (q w) = H v w) ∧
      (IsUnitarizable (τ.comp r) (realLieAction d) ↔ ∀ v, 0 ≤ (H v v).re) := by
  intro B
  obtain ⟨hb,hl⟩ := h.form_line hr hv ho (real_directions_span L) T hn ht
  refine ⟨nonzero_diagonal hb,fun u hu ↦ ?_⟩
  intro H
  obtain ⟨hi,hs,he,ha⟩ := (h.invariant T).normalized hl hu
  have hd (v) : (∀ w, H v w = 0) ↔ T v = 0 := by
    have h₀ (w) : H v w = 0 ↔ (D (T v)).val w = 0 :=
      mul_eq_zero.trans (or_iff_right (inv_ne_zero hu))
    simp_rw [h₀]
    constructor
    · intro hz
      apply D.injective
      rw [map_zero]
      exact Subtype.ext (LinearMap.ext hz)
    intro hz w
    rw [hz,map_zero]
    rfl
  obtain ⟨F,⟨hf,hf',hnd,hF⟩,huniq⟩ :=
    hi.descent hs q hq (fun v ↦ (hd v).trans (hk v))
  refine ⟨hi,hs,he,hd,ha,?_,unitarity_on_quotient q hq he ha hf hf' hnd hF⟩
  refine ⟨F,⟨⟨hf',hf.compact,fun X ↦ hf.lie _ ⟨X,rfl⟩⟩,hnd,hF⟩,?_⟩
  rintro A ⟨⟨hA,hK,hL⟩,hn',h₀⟩
  refine huniq A ⟨⟨hK,?_⟩,hA,hn',h₀⟩
  rintro _ ⟨X,rfl⟩
  exact hL X

end Langlands.HarishChandra

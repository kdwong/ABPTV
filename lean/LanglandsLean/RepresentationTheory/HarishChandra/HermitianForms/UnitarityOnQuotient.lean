import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianDescent
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.SemidefiniteRadical
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.JointActionGenerators

/-! # Positivity on a simple quotient -/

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

set_option maxHeartbeats 1700000 in
/-- A normalization at a single nonisotropic vector fixes the sign for the
unitarity criterion.

Blueprint: harish_chandra.unitarity_on_quotient
-/
theorem unitarity_on_quotient (q : Hom ρ σ τ d) (hq : Function.Surjective q)
    {B : V →ₗ⋆[ℂ] Dual ℂ V} {H : W →ₗ⋆[ℂ] Dual ℂ W} {u : V}
    (hu : B u u = 1)
    (hl : ∀ A, IsInvariantSesquilinear r U₀ ρ σ A → A = A u u • B)
    (hi : IsInvariantSesquilinear r U₀ τ d H) (hs : H.IsSymm) (hn : H.Nondegenerate)
    (he : ∀ v w, H (q v) (q w) = B v w) :
    IsUnitarizable (τ.comp r) (realLieAction d) ↔ ∀ v, 0 ≤ (B v v).re := by
  rw [isUnitarizable_iff]
  constructor
  · rintro ⟨A,⟨ha,hk,hg⟩,hp⟩
    let F : V →ₗ⋆[ℂ] Dual ℂ V := q.toLinearMap.dualMap.comp (A.comp q.toLinearMap)
    have hf : IsInvariantSesquilinear r U₀ ρ σ F := by
      constructor
      · intro k v w
        have h₁ (x) : q (ρ (r k) x) = τ (r k) (q x) := q.group.isIntertwining _ _ _ _
        change A (q (ρ (r k) v)) (q (ρ (r k) w)) = _
        rw [h₁,h₁]
        exact hk k _ _
      rintro _ ⟨X,rfl⟩ v w
      change A (q (σ _ v)) (q w) + A (q v) (q (σ _ w)) = 0
      rw [q.lie,q.lie]
      exact hg X _ _
    have hn₀ : q u ≠ 0 := by
      intro hz
      have h₁ := (he u u).trans hu
      rw [hz,map_zero] at h₁
      exact zero_ne_one h₁
    have hpos : 0 < (F u u).re := hp _ hn₀
    have hIm : (F u u).im = 0 := by
      have h₁ : conj (F u u) = F u u := ha.eq (q u) (q u)
      have h₂ := congrArg Complex.im h₁
      rw [Complex.conj_im] at h₂
      linarith
    intro v
    have hnn : 0 ≤ (F v v).re := by
      by_cases hv : q v = 0
      · change 0 ≤ (A (q v) (q v)).re
        simp [hv]
      exact (hp _ hv).le
    rw [hl F hf,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,
      Complex.mul_re,hIm,zero_mul,sub_zero] at hnn
    exact nonneg_of_mul_nonneg_right hnn hpos
  intro hp
  refine ⟨H,⟨hs,hi.compact,fun X ↦ hi.lie _ ⟨X,rfl⟩⟩,strict_positive_of_semidefinite hs ?_ hn⟩
  intro x
  obtain ⟨v,rfl⟩ := hq x
  rw [he]
  exact hp v

end Langlands.HarishChandra

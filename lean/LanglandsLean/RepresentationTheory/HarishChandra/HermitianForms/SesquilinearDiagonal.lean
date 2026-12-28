import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianDuality

/-! # Diagonal values and conjugate transposition -/

noncomputable section

open Langlands.RealCoveringGroups Module
open scoped ComplexConjugate

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {C K V g : Type*} [Group C] [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]
  {r : C →* K} {U : Set g} {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {B : V →ₗ⋆[ℂ] Dual ℂ V}

/-- Polarization of an arbitrary complex sesquilinear form.

Blueprint: harish_chandra.sesquilinear_diagonal
-/
theorem nonzero_diagonal (h : B ≠ 0) : ∃ v, B v v ≠ 0 := by
  by_contra! hn
  apply h
  ext v w
  have he (t : ℂ) : t * B v w + conj t * B w v = 0 := by
    have ht := hn (v + t • w)
    rw [map_add B,LinearMap.add_apply,map_add,hn,map_smul,zero_add,
      map_add,hn,add_zero,map_smulₛₗ,LinearMap.smul_apply] at ht
    exact ht
  have h₁ : B v w + B w v = 0 := by simpa using he 1
  have h₂ := he Complex.I
  rw [Complex.conj_I,eq_neg_of_add_eq_zero_right h₁,neg_mul_neg,← add_mul] at h₂
  exact (mul_eq_zero.mp h₂).resolve_left (by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero)

/-- Conjugate transposition preserves the invariance equations.

Blueprint: harish_chandra.sesquilinear_diagonal
-/
theorem IsInvariantSesquilinear.adjoint (h : IsInvariantSesquilinear r U ρ σ B) :
    ∃ A : V →ₗ⋆[ℂ] Dual ℂ V, IsInvariantSesquilinear r U ρ σ A ∧
      ∀ v w, A v w = conj (B w v) := by
  let A : V →ₗ⋆[ℂ] Dual ℂ V :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun v w ↦ conj (B w v))
      (fun u v w ↦ by simp)
      (fun c u w ↦ by simp)
      (fun u v w ↦ by simp)
      (fun c u w ↦ by simp)
  refine ⟨A,⟨?_,?_⟩,fun _ _ ↦ rfl⟩
  · intro k v w
    exact congrArg (conj : ℂ → ℂ) (h.compact k w v)
  intro X hx v w
  change conj (B w (σ X v)) + conj (B (σ X w) v) = 0
  rw [add_comm,← map_add,h.lie X hx,map_zero]

/-- The invariance equations are homogeneous in the form.

Blueprint: harish_chandra.sesquilinear_diagonal
-/
theorem IsInvariantSesquilinear.smul (h : IsInvariantSesquilinear r U ρ σ B) (z : ℂ) :
    IsInvariantSesquilinear r U ρ σ (z • B) := by
  constructor
  · intro k v w
    simp only [LinearMap.smul_apply,h.compact]
  intro X hx v w
  simp only [LinearMap.smul_apply,← smul_add,h.lie X hx,smul_zero]

end Langlands.HarishChandra

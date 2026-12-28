import LanglandsLean.RepresentationTheory.HarishChandra.Families.VectorPolynomial
import Mathlib.RingTheory.Finiteness.Lattice

/-! # Polynomial functions with values in an arbitrary vector space -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Finite sums of vector monomials on the parameter line.

Blueprint: harish_chandra.polynomial_vectors
-/
def polynomialVectors (V : Type*) [AddCommGroup V] [Module ℂ V] : Submodule ℂ (ℂ → V) :=
  Submodule.span ℂ {x | ∃ (n : ℕ) (v : V), x = fun t : ℂ ↦ t ^ n • v}

namespace polynomialVectors

variable {x : ℂ → V}

/-- Constant sections.

Blueprint: harish_chandra.polynomial_vectors
-/
theorem constant (v : V) : (fun _ : ℂ ↦ v) ∈ polynomialVectors V :=
  Submodule.subset_span ⟨0,v,funext fun t ↦ by rw [pow_zero,one_smul]⟩

/-- Linear images are polynomial sections.

Blueprint: harish_chandra.polynomial_vectors
-/
theorem post (A : V →ₗ[ℂ] W) (h : x ∈ polynomialVectors V) :
    (fun t ↦ A (x t)) ∈ polynomialVectors W := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n,v,rfl⟩ := h
    exact Submodule.subset_span ⟨n,A v,funext fun _ ↦ map_smul A _ _⟩
  | zero => simp only [Pi.zero_apply, map_zero]; exact constant 0
  | add f g _ _ hf hg =>
    simp only [Pi.add_apply,map_add]
    exact (polynomialVectors W).add_mem hf hg
  | smul c f _ hf =>
    simp only [Pi.smul_apply,map_smul]
    exact (polynomialVectors W).smul_mem c hf

/-- Multiplication by the coordinate.

Blueprint: harish_chandra.polynomial_vectors
-/
theorem parameter (h : x ∈ polynomialVectors V) :
    (fun t ↦ t • x t) ∈ polynomialVectors V := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n,v,rfl⟩ := h
    exact Submodule.subset_span ⟨n+1,v,funext fun t ↦ by rw [pow_succ',mul_smul]⟩
  | zero => simp only [Pi.zero_apply, smul_zero]; exact constant 0
  | add f g _ _ hf hg =>
    simp only [Pi.add_apply,smul_add]
    exact (polynomialVectors V).add_mem hf hg
  | smul c f _ hf =>
    simp only [Pi.smul_apply,smul_comm _ c]
    exact (polynomialVectors V).smul_mem c hf

/-- The range lies in a finite-dimensional space.

Blueprint: harish_chandra.polynomial_vectors
-/
theorem finite (h : x ∈ polynomialVectors V) :
    ∃ U : Submodule ℂ V, Module.Finite ℂ U ∧ ∀ t, x t ∈ U := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n,v,rfl⟩ := h
    exact ⟨Submodule.span ℂ {v},inferInstance,fun t ↦
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)⟩
  | zero => exact ⟨⊥,inferInstance,fun _ ↦ Submodule.zero_mem _⟩
  | add f g _ _ hf hg =>
    obtain ⟨U,hU,hu⟩ := hf
    obtain ⟨W,hW,hw⟩ := hg
    exact ⟨U ⊔ W,inferInstance,fun t ↦ Submodule.mem_sup.mpr ⟨_,hu t,_,hw t,rfl⟩⟩
  | smul c f _ hf =>
    obtain ⟨U,hU,hu⟩ := hf
    exact ⟨U,hU,fun t ↦ U.smul_mem _ (hu t)⟩

/-- Subtracting the constant section permits division by the parameter.

Blueprint: harish_chandra.polynomial_vectors
-/
theorem divide (h : x ∈ polynomialVectors V) :
    ∃ y ∈ polynomialVectors V, ∀ t, x t = x 0 + t • y t := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n,v,rfl⟩ := h
    cases n with
    | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
    | succ n =>
      refine ⟨fun t : ℂ ↦ t ^ n • v,Submodule.subset_span ⟨n,v,rfl⟩,fun t ↦ ?_⟩
      change t ^ (n + 1) • v = (0 : ℂ) ^ (n + 1) • v + t • t ^ n • v
      rw [pow_succ',zero_pow (Nat.succ_ne_zero n),zero_smul,zero_add,mul_smul]
  | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨y,hy,he⟩ := hf
    obtain ⟨z,hz,hz'⟩ := hg
    refine ⟨_,(polynomialVectors V).add_mem hy hz,fun t ↦ ?_⟩
    simp only [Pi.add_apply,smul_add]
    rw [he t,hz' t,add_add_add_comm]
  | smul c f _ hf =>
    obtain ⟨y,hy,he⟩ := hf
    refine ⟨_,(polynomialVectors V).smul_mem c hy,fun t ↦ ?_⟩
    simp only [Pi.smul_apply]
    rw [he t,smul_add,smul_comm c t]

end polynomialVectors

end Langlands.HarishChandra

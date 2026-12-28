import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.OperatorValue
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.HasMultiple

/-! # Common factors of the coefficients of a product -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

variable {Ω K V W E : Type*} [Group K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W} {κ : Representation ℂ K E}

variable {R : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω} {x : Ω} {G : ComplexAffineGroup K}
  {p m n : Ω → ℂ} {A : Ω → ρ.IntertwiningMap τ} {B : Ω → τ.IntertwiningMap κ}

/-- A common factor on each side gives their product as a common
factor in the composite.

Blueprint: harish_chandra.multiple_operators
-/
theorem multiple_comp (hG : G.IsReductive) (hr : G.IsRational ρ)
    (ha : G.FiniteMultiplicities τ)
    (hA : ∀ v (f : Dual ℂ W), HasMultiple R S x p m (fun z ↦ f (A z v)))
    (hB : ∀ v (f : Dual ℂ E), HasMultiple R S x p n (fun z ↦ f (B z v)))
    (v : V) (f : Dual ℂ E) :
    HasMultiple R S x p (m*n) (fun z ↦ f (B z (A z v))) := by
  obtain ⟨F,hF,hv⟩ := finite_images hG ha hr v
  obtain ⟨r,e,l,he,_⟩ := finite_expansion (fun z ↦ A z v) ⟨F,hF,fun z ↦ hv (A z)⟩ 0
  have h := HasMultiple.sum Finset.univ (fun i z ↦ l i (A z v) * f (B z (e i)))
    fun i _ ↦ (hA v (l i)).mul (hB (e i) f)
  refine h.congr fun z _ ↦ ?_
  exact ((congrArg (fun w ↦ f (B z w)) (he z)).trans
    (by simp only [map_sum,map_smul,smul_eq_mul])).symm

/-- Multiplication by a generic inverse rules out a common zero when
its denominators can be cancelled modulo the common factor.

Blueprint: harish_chandra.multiple_operators
-/
theorem multiple_inverse (hG : G.IsReductive) (hr : G.IsRational ρ)
    (ha : G.FiniteMultiplicities τ) (hp : p ∈ R)
    (hs : ∀ y, ∀ q ∈ R, (∀ z ∈ S, q z = 0) → q y = 0)
    {C : Ω → τ.IntertwiningMap ρ} (hi : ∀ z ∈ S, ∀ v, C z (A z v) = v)
    (hA : ∀ v (f : Dual ℂ W), HasMultiple R S x p p (fun z ↦ f (A z v)))
    (hC : ∀ v (f : Dual ℂ V), HasMultiple R S x p 1 (fun z ↦ f (C z v)))
    (u : V) (f : Dual ℂ V) (hu : f u ≠ 0) : p x ≠ 0 := by
  have h := multiple_comp hG hr ha hA hC u ((f u)⁻¹ • f)
  rw [mul_one] at h
  apply HasMultiple.one_of_constant _ hp hs
  refine h.congr fun z hz ↦ ?_
  rw [hi z hz,LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hu]

end Langlands.HarishChandra

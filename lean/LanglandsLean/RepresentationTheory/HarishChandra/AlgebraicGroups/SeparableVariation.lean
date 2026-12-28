import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.PolynomialVariation
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Trace

/-! # Quadratic vanishing for a separable orbit -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Orbit

variable {K ι A : Type*} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
  {F : ι → K → ℂ}

/-- The separable polynomial identity eliminates the first variation.

Blueprint: harish_chandra.separable_variation
-/
theorem separable_variation (T : K → A) (a : A)
    (hd : ∀ l : Dual ℂ A, ∃ i, ∀ k, l (T k - a) = F i k)
    (p : Polynomial ℂ) (hp : p.Separable) (h₀ : aeval a p = 0) (hT : ∀ k, aeval (T k) p = 0)
    (f : Dual ℂ A) (hf : ∀ u, f (u * a) = f (a * u)) :
    (fun k ↦ f (T k - a)) ∈ second F := by
  obtain ⟨r,q,hq⟩ := hp
  have h₁ := congrArg (aeval a) hq
  rw [map_add,map_mul,h₀,mul_zero,zero_add,map_mul,map_one] at h₁
  have hc : aeval a q * a = a * aeval a q := by
    simpa only [map_mul,aeval_X] using congrArg (aeval a) (mul_comm q X)
  let l := f.comp (LinearMap.mulLeft ℂ (aeval a q))
  have hl (u) : l (u*a) = l (a*u) := by
    change f (aeval a q * (u*a)) = f (aeval a q * (a*u))
    rw [← mul_assoc,hf,← mul_assoc,← hc,mul_assoc]
  have h := (polynomial_variation T a hd p).2 l hl
  have he (v) : l (aeval a (derivative p) * v) = f v := by
    change f (aeval a q * (aeval a (derivative p) * v)) = _
    rw [← mul_assoc,h₁,one_mul]
  simp only [hT,h₀,sub_self,map_zero,zero_sub,he] at h
  simpa only [Pi.neg_def,neg_neg] using (second F).neg_mem h

/-- The trace against any element of the centralizer vanishes to second order.

Blueprint: harish_chandra.separable_variation
-/
theorem semisimple_variation {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (T : K → End ℂ V) (a : End ℂ V)
    (hd : ∀ l : Dual ℂ (End ℂ V), ∃ i, ∀ k, l (T k - a) = F i k)
    (ha : a.IsSemisimple) (ht : ∀ k, ∃ u : V ≃ₗ[ℂ] V, T k = u.conjAlgEquiv ℂ a)
    (c : End ℂ V) (hc : c * a = a * c) :
    (fun k ↦ LinearMap.trace ℂ V (c * (T k - a))) ∈ second F := by
  refine separable_variation T a hd (minpoly ℂ a)
    (PerfectField.separable_iff_squarefree.mpr ha.minpoly_squarefree) (minpoly.aeval ℂ a)
    ?_ ((LinearMap.trace ℂ V).comp (LinearMap.mulLeft ℂ c)) ?_
  · intro k
    obtain ⟨u,hu⟩ := ht k
    rw [hu,aeval_algHom_apply,minpoly.aeval,map_zero]
  · intro v
    change LinearMap.trace ℂ V (c * (v*a)) = LinearMap.trace ℂ V (c * (a*v))
    rw [LinearMap.trace_mul_cycle',← mul_assoc,← hc,mul_assoc]

end Langlands.HarishChandra.Orbit

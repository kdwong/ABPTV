import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Traces of endomorphisms respecting a real structure -/

noncomputable section

open Module
open scoped ComplexConjugate

namespace Langlands.HarishChandra

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

/-- The trace of a complex linear endomorphism commuting with a real
structure is real.

Blueprint: harish_chandra.trace_real_structure
-/
theorem trace_real_structure (σ : V →ₗ⋆[ℂ] V) (hi : Function.Involutive σ)
    (T : End ℂ V) (hT : ∀ x, σ (T x) = T (σ x)) :
    conj (LinearMap.trace ℂ V T) = LinearMap.trace ℂ V T := by
  let b := Module.finBasis ℂ V
  let f (i : Fin (Module.finrank ℂ V)) : Dual ℂ V :=
    { toFun := fun v ↦ conj (b.coord i (σ v))
      map_add' := fun x y ↦ by rw [map_add,map_add,map_add]
      map_smul' := fun c v ↦ by
        rw [map_smulₛₗ,map_smul,smul_eq_mul,map_mul,starRingEnd_self_apply]
        rfl }
  have h₁ : T = ∑ i, (b.coord i).smulRight (T (b i)) := by
    ext v
    have h := congrArg T (b.sum_repr v)
    simp only [map_sum,map_smul] at h
    simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,Basis.coord_apply]
    exact h.symm
  have h₂ : T = ∑ i, (f i).smulRight (σ (T (b i))) := by
    ext v
    have h := congrArg σ (congrArg T (b.sum_repr (σ v)))
    simp only [map_sum,map_smul,map_smulₛₗ] at h
    rw [hT,hi] at h
    simp only [LinearMap.sum_apply,LinearMap.smulRight_apply]
    exact h.symm
  conv_lhs => rw [h₁]
  conv_rhs => rw [h₂]
  simp only [map_sum,LinearMap.trace_smulRight]
  exact Finset.sum_congr rfl (fun i _ ↦ by
    change conj (b.coord i (T (b i))) = conj (b.coord i (σ (σ (T (b i)))))
    rw [hi])

end Langlands.HarishChandra

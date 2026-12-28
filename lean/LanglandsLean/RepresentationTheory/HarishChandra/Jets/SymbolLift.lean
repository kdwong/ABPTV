import LanglandsLean.RepresentationTheory.HarishChandra.Families.PolynomialOperators

/-! # First order lifts of multiplication operators on compact sections -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {K V M E : Type*} [Group K] [Monoid M]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  (π : ℂ → Representation ℂ M V) (ρ : Representation ℂ K V) (q : V →ₗ[ℂ] E)
  (f : K → ℂ) (A : End ℂ V) (B : ℂ → End ℂ V)

/-- A family preserving the submodules at reciprocal parameters,
with constant term multiplication by the function f.

Blueprint: harish_chandra.symbol_lift
-/
structure IsSymbolLift : Prop where
  value : ∀ k v, q (ρ k (A v)) = f k • q (ρ k v)
  polynomial : B ∈ polynomialOperators V
  stable : (fun t : ℂ ↦ A + t • B t) ∈ operatorsAtInfinity π

namespace IsSymbolLift

/-- Constant functions have lifts with zero correction.

Blueprint: harish_chandra.symbol_lift
-/
theorem constant (c : ℂ) :
    IsSymbolLift π ρ q (algebraMap ℂ (K → ℂ) c) (c • 1) 0 := by
  refine ⟨fun k v ↦ ?_,(polynomialOperators V).zero_mem,?_⟩
  · change q (ρ k (c • v)) = c • q (ρ k v)
    rw [map_smul,map_smul]
  · simp only [Pi.zero_apply,smul_zero,add_zero]
    exact (operatorsAtInfinity π).algebraMap_mem c

variable {π ρ q f A B} {g : K → ℂ} {C : End ℂ V} {D : ℂ → End ℂ V}
  (h : IsSymbolLift π ρ q f A B) (h' : IsSymbolLift π ρ q g C D)

include h

include h' in
/-- Addition of lifts.

Blueprint: harish_chandra.symbol_lift
-/
theorem add : IsSymbolLift π ρ q (f+g) (A+C) (B+D) := by
  refine ⟨fun k v ↦ ?_,(polynomialOperators V).add_mem h.polynomial h'.polynomial,?_⟩
  · rw [LinearMap.add_apply,map_add,map_add,h.value,h'.value,Pi.add_apply,add_smul]
  · convert (operatorsAtInfinity π).add_mem h.stable h'.stable using 1
    funext t
    rw [Pi.add_apply,Pi.add_apply,smul_add,add_add_add_comm]

/-- Scalar multiples of lifts.

Blueprint: harish_chandra.symbol_lift
-/
theorem smul (c : ℂ) : IsSymbolLift π ρ q (c • f) (c • A) (c • B) := by
  refine ⟨fun k v ↦ ?_,(polynomialOperators V).smul_mem h.polynomial c,?_⟩
  · rw [LinearMap.smul_apply,map_smul,map_smul,h.value,Pi.smul_apply,smul_smul]
    rfl
  · convert (operatorsAtInfinity π).smul_mem h.stable c using 1
    funext t
    simp only [Pi.smul_apply,smul_add,smul_comm t c]

include h' in
/-- Product of two lifts to first order with polynomial remainder.

Blueprint: harish_chandra.symbol_lift
-/
theorem mul : IsSymbolLift π ρ q (f*g) (A*C)
    (fun t ↦ A * D t + B t * (C + t • D t)) := by
  refine ⟨fun k v ↦ ?_,?_,?_⟩
  · rw [End.mul_apply,h.value,h'.value,smul_smul,Pi.mul_apply]
  · exact (polynomialOperators V).add_mem
      ((polynomialOperators V).mul_mem (polynomialOperators.constant A) h'.polynomial)
      ((polynomialOperators V).mul_mem h.polynomial h'.stable.1)
  · convert (operatorsAtInfinity π).mul_mem h.stable h'.stable using 1
    funext t
    simp only [Pi.mul_apply,add_mul,mul_add,smul_add,mul_smul_comm,smul_mul_assoc,add_assoc,
      add_left_comm]

/-- Separation of compact translates gives uniqueness of the multiplier.

Blueprint: harish_chandra.symbol_lift
-/
theorem unique (h'' : IsSymbolLift π ρ q f C D)
    (hs : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0) : A = C := by
  exact LinearMap.ext fun v ↦ sub_eq_zero.mp (hs _ fun k ↦ by
    rw [map_sub,map_sub,h.value,h''.value,sub_self])

/-- The divided difference of two lifts belongs to the algebra at infinity.

Blueprint: harish_chandra.symbol_lift
-/
theorem difference (h'' : IsSymbolLift π ρ q f C D)
    (hs : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0) : B-D ∈ operatorsAtInfinity π := by
  obtain rfl := h.unique h'' hs
  refine ⟨(polynomialOperators V).sub_mem h.polynomial h''.polynomial, ?_⟩
  intro t ht U v hv
  have hm := U.toSubmodule.sub_mem (h.stable.2 t ht U v hv) (h''.stable.2 t ht U v hv)
  change (A + t • B t) v - (A + t • D t) v ∈ U.toSubmodule at hm
  rw [LinearMap.add_apply,LinearMap.add_apply,add_sub_add_left_eq_sub,
    LinearMap.smul_apply,LinearMap.smul_apply,← smul_sub] at hm
  have he := U.toSubmodule.smul_mem t⁻¹ hm
  rw [inv_smul_smul₀ ht] at he
  exact he

end IsSymbolLift

end Langlands.HarishChandra

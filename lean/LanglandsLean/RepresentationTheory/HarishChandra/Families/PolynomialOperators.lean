import LanglandsLean.RepresentationTheory.HarishChandra.Families.SpectralLine
import Mathlib.RepresentationTheory.Subrepresentation

/-! # Operators on polynomial vector functions and evaluation at infinity -/

noncomputable section

open Module

namespace Langlands.HarishChandra

local notation "R" => Algebra.adjoin ℂ (Set.range (fun l : Dual ℂ ℂ ↦ (l : ℂ → ℂ)))

variable (V : Type*) [AddCommGroup V] [Module ℂ V]

/-- Families of linear operators preserving weakly polynomial vector functions.

Blueprint: harish_chandra.polynomial_operators
-/
def polynomialOperators : Subalgebra ℂ (ℂ → End ℂ V) where
  carrier := {T | ∀ v : ℂ → V, (∀ f : Dual ℂ V, (fun t ↦ f (v t)) ∈ R) →
    ∀ f : Dual ℂ V, (fun t ↦ f (T t (v t))) ∈ R}
  add_mem' := fun {A B} ha hb v hv f ↦ by
    simp only [Pi.add_apply,LinearMap.add_apply,map_add]
    exact (R).add_mem (ha v hv f) (hb v hv f)
  mul_mem' := fun {A B} ha hb v hv f ↦ ha (fun t ↦ B t (v t)) (hb v hv) f
  algebraMap_mem' := fun c v hv f ↦ hv (f.comp (algebraMap ℂ (End ℂ V) c))
  one_mem' := fun v hv f ↦ hv f
  zero_mem' := fun v hv f ↦ hv (f.comp 0)

variable {V}

/-- Constant operators preserve weak polynomiality.

Blueprint: harish_chandra.polynomial_operators
-/
theorem polynomialOperators.constant (A : End ℂ V) :
    (fun _ ↦ A) ∈ polynomialOperators V := fun _ hv f ↦ hv (f.comp A)

/-- Multiplication by the coordinate times a fixed operator.

Blueprint: harish_chandra.polynomial_operators
-/
theorem polynomialOperators.variable_smul (A : End ℂ V) :
    (fun t : ℂ ↦ t • A) ∈ polynomialOperators V := by
  intro v hv f
  simp only [LinearMap.smul_apply,map_smul,smul_eq_mul]
  have ht : (fun t : ℂ ↦ t) ∈ R := Algebra.subset_adjoin ⟨LinearMap.id,rfl⟩
  exact (R).mul_mem ht (hv (f.comp A))

/-- In particular, ordinary coefficients are polynomial.

Blueprint: harish_chandra.polynomial_operators
-/
theorem polynomialOperators.coefficient {A : ℂ → End ℂ V}
    (ha : A ∈ polynomialOperators V) (v : V) (f : Dual ℂ V) :
    (fun t ↦ f (A t v)) ∈ R :=
  ha (fun _ ↦ v) (fun l ↦ (R).algebraMap_mem (l v)) f

variable {M : Type*} [Monoid M] (π : ℂ → Representation ℂ M V)

/-- The families of operators preserving all submodules at reciprocal parameters.

Blueprint: harish_chandra.polynomial_operators
-/
def operatorsAtInfinity : Subalgebra ℂ (ℂ → End ℂ V) where
  carrier := {T | T ∈ polynomialOperators V ∧ ∀ t : ℂ, t ≠ 0 →
    ∀ U : Subrepresentation (π t⁻¹), ∀ v ∈ U, T t v ∈ U}
  add_mem' := fun ha hb ↦ ⟨(polynomialOperators V).add_mem ha.1 hb.1,
    fun t ht U v hv ↦ U.toSubmodule.add_mem (ha.2 t ht U v hv) (hb.2 t ht U v hv)⟩
  mul_mem' := fun ha hb ↦ ⟨(polynomialOperators V).mul_mem ha.1 hb.1,
    fun t ht U v hv ↦ ha.2 t ht U _ (hb.2 t ht U v hv)⟩
  algebraMap_mem' := fun c ↦ ⟨(polynomialOperators V).algebraMap_mem c,
    fun _ _ U _ hv ↦ U.toSubmodule.smul_mem c hv⟩
  one_mem' := ⟨(polynomialOperators V).one_mem,fun _ _ _ _ hv ↦ hv⟩
  zero_mem' := ⟨(polynomialOperators V).zero_mem,fun _ _ U _ _ ↦ U.toSubmodule.zero_mem⟩

/-- Pointwise action of the multiplicative monoid.

Blueprint: harish_chandra.polynomial_operators
-/
def operatorsAtInfinity.action (t : ℂ) : Representation ℂ (operatorsAtInfinity π) V where
  toFun A := A.val t
  map_one' := rfl
  map_mul' _ _ := rfl

end Langlands.HarishChandra

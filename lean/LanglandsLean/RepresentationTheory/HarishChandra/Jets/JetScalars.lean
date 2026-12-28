import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetMultipliers
import Mathlib.Algebra.Lie.OfAssociative

/-! # Endomorphisms acting by scalar multiplication on jets -/

noncomputable section

open Module LieAlgebra

namespace Langlands.HarishChandra.Jet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k g E V : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  (D : g →ₗ⁅ℂ⁆ End ℂ V) (j : k → g) (q : V →ₗ[ℂ] E)

/-- Successive commutators in the given compact directions.

Blueprint: harish_chandra.jet_scalars
-/
def derivatives : List k → End ℂ (End ℂ V)
  | [] => 1
  | X :: w => (derivatives w).comp (ad ℂ (End ℂ V) (D (j X)))

/-- Scalar multiplication at evaluation, including all compact derivatives.

Blueprint: harish_chandra.jet_scalars
-/
def multipliers : Submodule ℂ (End ℂ V) where
  carrier := {A | ∀ w, ∃ c : ℂ, ∀ v, q (derivatives D j w A v) = c • q v}
  zero_mem' w := ⟨0,fun v ↦ by rw [map_zero,LinearMap.zero_apply,map_zero,zero_smul]⟩
  add_mem' ha hb w := by
    obtain ⟨a,he⟩ := ha w
    obtain ⟨b,hf⟩ := hb w
    exact ⟨a+b,fun v ↦ by rw [map_add,LinearMap.add_apply,map_add,he,hf,add_smul]⟩
  smul_mem' c _ ha w := by
    obtain ⟨a,he⟩ := ha w
    exact ⟨c*a,fun v ↦ by rw [map_smul,LinearMap.smul_apply,map_smul,he,mul_smul]⟩

variable {D j q} {A : End ℂ V}

/-- The order zero identity for multipliers.

Blueprint: harish_chandra.jet_scalars
-/
theorem scalar (h : A ∈ multipliers D j q) : ∃ c : ℂ, ∀ v, q (A v) = c • q v :=
  h []

private theorem compact (h : A ∈ multipliers D j q) (Z : k) :
    ⁅D (j Z),A⁆ ∈ multipliers D j q := fun w ↦ h (Z :: w)

/-- Stability under differentiation in an arbitrary direction.

Blueprint: harish_chandra.jet_scalars
-/
theorem commute (h : A ∈ multipliers D j q)
    (hs : ∀ X, ∃ Y Z, X = Y + j Z ∧ ∃ B : End ℂ E, ∀ v, q (D Y v) = B (q v))
    (X : g) : ⁅D X,A⁆ ∈ multipliers D j q := by
  intro w
  induction w generalizing X A with
  | nil =>
    obtain ⟨Y,Z,rfl,B,hb⟩ := hs X
    obtain ⟨a,ha⟩ := scalar h
    obtain ⟨c,hc⟩ := scalar (compact h Z)
    refine ⟨c,fun v ↦ ?_⟩
    change q (⁅D (Y + j Z),A⁆ v) = c • q v
    rw [map_add,add_lie,LinearMap.add_apply,map_add,hc]
    change q (D Y (A v) - A (D Y v)) + _ = _
    rw [map_sub,hb,ha,map_smul,ha,hb,sub_self,zero_add]
  | cons Z w ih =>
    obtain ⟨a,ha⟩ := ih h ⁅j Z,X⁆
    obtain ⟨b,hb⟩ := ih (compact h Z) X
    refine ⟨a+b,fun v ↦ ?_⟩
    change q (derivatives D j w ⁅D (j Z),⁅D X,A⁆⁆ v) = _
    rw [leibniz_lie,← D.map_lie,map_add,LinearMap.add_apply,map_add,ha,hb,add_smul]

/-- The linear part of the action in a common compact realization
belongs to the space of multipliers.

Blueprint: harish_chandra.jet_scalars
-/
theorem linear_symbol (M : g → End ℂ V)
    (he : ∀ X, ∃ c : ℂ, ∀ v, q (M X v) = c • q v)
    (hk : ∀ Z X, ⁅D (j Z),M X⁆ = M ⁅j Z,X⁆) (X : g) :
    M X ∈ multipliers D j q := by
  intro w
  induction w generalizing X with
  | nil => exact he X
  | cons Z w ih =>
    change ∃ c : ℂ, ∀ v, q (derivatives D j w ⁅D (j Z),M X⁆ v) = c • q v
    rw [hk]
    exact ih _

end Langlands.HarishChandra.Jet

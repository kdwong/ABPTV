import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.OperatorIdeal
import LanglandsLean.RepresentationTheory.HarishChandra.Families.PolynomialSections

/-! # Comparison of two generically equivalent families -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {Ω V M : Type*} [AddCommGroup V] [Module ℂ V] [Monoid M]
  (π τ : Ω → Representation ℂ M V) (R : Subalgebra ℂ (Ω → ℂ)) {S : Set Ω} (x : Ω)
  (e : ∀ z ∈ S, Representation.Equiv (π z) (τ z)) (W : Subrepresentation (τ x))

/-- Paired endomorphism families whose second member specializes into a
given subrepresentation. The first value must preserve all subrepresentations.

Blueprint: harish_chandra.comparison_ideal
-/
def comparisonIdeal : Submodule ℂ (End ℂ V) where
  carrier := {T | (∀ C : Subrepresentation (π x), ∀ v ∈ C, T v ∈ C) ∧
    ∃ A B : Ω → End ℂ V, PreservesSections R A ∧ PreservesSections R B ∧ A x = T ∧
      (∀ z, ∀ hz : z ∈ S, ∀ v, e z hz (A z v) = B z (e z hz v)) ∧
      ∀ v, B x v ∈ W}
  zero_mem' := ⟨fun C _ _ ↦ C.toSubmodule.zero_mem,_,_,PreservesSections.const 0,
    PreservesSections.const 0,rfl,fun z hz _ ↦ map_zero (e z hz),fun _ ↦ W.toSubmodule.zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨hu,A,B,ha,hb,rfl,he,hw⟩ ⟨hv,C,D,hc,hd,rfl,hf,ht⟩
    exact ⟨fun U v h ↦ U.toSubmodule.add_mem (hu U v h) (hv U v h),_,_,ha.add hc,hb.add hd,rfl,
      fun z hz v ↦ by rw [LinearMap.add_apply,map_add,he,hf,LinearMap.add_apply],
      fun v ↦ W.toSubmodule.add_mem (hw v) (ht v)⟩
  smul_mem' := by
    rintro c _ ⟨hu,A,B,ha,hb,rfl,he,hw⟩
    exact ⟨fun U v h ↦ U.toSubmodule.smul_mem _ (hu U v h),_,_,ha.smul c,hb.smul c,rfl,
      fun z hz v ↦ by rw [LinearMap.smul_apply,map_smul,he,LinearMap.smul_apply],
      fun v ↦ W.toSubmodule.smul_mem c (hw v)⟩

/-- Left and right multiplication, products and preservation of subrepresentations.

Blueprint: harish_chandra.comparison_ideal
-/
theorem comparison_ideal
    (hp : ∀ m, PreservesSections R (fun z ↦ π z m))
    (hq : ∀ m, PreservesSections R (fun z ↦ τ z m)) :
    IsOperatorIdeal (π x) (comparisonIdeal π τ R x e W) := by
  have ht (z) (hz : z ∈ S) (m v) : e z hz (π z m v) = τ z m (e z hz v) :=
    (e z hz).isIntertwining _ _ m v
  constructor
  · rintro m _ ⟨hu,A,B,ha,hb,rfl,he,hw⟩
    refine ⟨fun C v h ↦ C.apply_mem_toSubmodule m (hu C v h),_,_,(hp m).mul ha,
      (hq m).mul hb,rfl,?_,fun v ↦ W.apply_mem_toSubmodule m (hw v)⟩
    intro z hz v
    rw [End.mul_apply,ht z hz,he,End.mul_apply]
  · rintro m _ ⟨hu,A,B,ha,hb,rfl,he,hw⟩
    refine ⟨fun C v h ↦ hu C _ (C.apply_mem_toSubmodule m h),_,_,ha.mul (hp m),
      hb.mul (hq m),rfl,?_,fun v ↦ hw _⟩
    intro z hz v
    rw [End.mul_apply,he,ht z hz,End.mul_apply]
  · rintro _ _ ⟨hu,A,B,ha,hb,rfl,he,hw⟩ ⟨hv,C,D,hc,hd,rfl,hf,ht⟩
    refine ⟨fun U v h ↦ hu U _ (hv U v h),_,_,ha.mul hc,hb.mul hd,rfl,?_,fun v ↦ hw _⟩
    intro z hz v
    rw [End.mul_apply,he,hf,End.mul_apply]
  exact fun _ h ↦ h.1

end Langlands.HarishChandra

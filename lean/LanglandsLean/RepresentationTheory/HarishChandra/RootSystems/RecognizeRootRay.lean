import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedPerturbation
import Mathlib.Algebra.Module.Submodule.Union

/-! # Recognition of a restricted root ray from its zero hyperplane -/

noncomputable section

open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} {b : R.Base}
  [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

set_option maxHeartbeats 1500000 in
/-- A functional positive at one interior point and nonzero on all regular points
is a positive multiple of a positive root.

Blueprint: unitary_shimura.recognize_root_ray
-/
theorem recognize_root_ray (f : Dual ℝ (Dual ℝ X)) {δ : Dual ℝ X}
    (hd : ∀ i ∈ b.support, 0 < δ (R.root i)) (hp : 0 < f δ)
    (hf : ∀ x : Dual ℝ X, (∀ i, x (R.root i) ≠ 0) → f x ≠ 0) :
    ∃ i : ι, ∃ c : ℝ, b.IsPos i ∧ 0 < c ∧ ∀ x, f x = c * x (R.root i) := by
  classical
  have he : ∃ i, ∀ x : LinearMap.ker f, x.val (R.root i) = 0 := by
    by_contra! hn
    let a : ι → Dual ℝ (Dual ℝ X) := fun i ↦ Module.Dual.eval ℝ X (R.root i)
    have ha (i) : ∃ x ∈ LinearMap.ker f, a i x ≠ 0 := by
      obtain ⟨x,hx⟩ := hn i
      exact ⟨x.val,x.property,hx⟩
    obtain ⟨x,hx,hx'⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (LinearMap.ker f) a ha
    exact hf x hx' hx
  obtain ⟨i,hi⟩ := he
  have he' : ∃ j, b.IsPos j ∧ ∀ x : LinearMap.ker f, x.val (R.root j) = 0 := by
    let := R.indexNeg
    rcases Base.IsPos.or_neg b i with h | h
    · exact ⟨i,h,hi⟩
    refine ⟨-i,h,fun x ↦ ?_⟩
    change x.val (R.root (R.reflectionPerm i i)) = 0
    rw [R.root_reflectionPerm,R.reflection_apply_self,map_neg,hi,neg_zero]
  obtain ⟨j,hj,h⟩ := he'
  have hδ := restricted_strict hd hj
  refine ⟨j,f δ / δ (R.root j),hj,div_pos hp hδ,fun x ↦ ?_⟩
  have hk : f δ • x - f x • δ ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  have hz := h ⟨_,hk⟩
  change (f δ • x - f x • δ) (R.root j) = 0 at hz
  rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
    sub_eq_zero] at hz
  rw [div_mul_eq_mul_div,eq_div_iff hδ.ne']
  exact hz.symm

end Langlands.RealCoveringGroups.StandardIntegral

import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CorootProjection

/-! # Restriction of a compatible complex positive system -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} {b : R.Base}
  {η T : Type*} [AddCommGroup T] [Module ℂ T]
  {Φ : RootPairing η ℂ (Dual ℂ T) T} {B : Φ.Base}

section
variable [Finite ι] [R.IsCrystallographic]

/-- A positive root is a nonnegative real sum of the simple roots.

Blueprint: unitary_shimura.restricted_simple_expansion
-/
theorem positive_expansion {k : ι} (hk : b.IsPos k) :
    ∃ c : b.support → ℝ, (∀ i, 0 ≤ c i) ∧ R.root k = ∑ i, c i • R.root i := by
  have hs (j) (hj : j ∈ b.support) :
      ∃ c : b.support → ℝ, (∀ i, 0 ≤ c i) ∧ R.root j = ∑ i, c i • R.root i := by
    refine ⟨fun i ↦ if i = ⟨j,hj⟩ then 1 else 0,fun i ↦ ?_,?_⟩
    · dsimp only
      split <;> norm_num
    simp [ite_smul]
  refine hk.induction_on_add hs ?_
  intro i j l he hi hj
  obtain ⟨c,hc,hi'⟩ := hi
  obtain ⟨d,hd,hj'⟩ := hs j hj
  refine ⟨fun i ↦ c i + d i,fun i ↦ add_nonneg (hc i) (hd i),?_⟩
  simp only [he,hi',hj',add_smul,Finset.sum_add_distrib]

/-- A zero or positive multiple of a positive root has a simple expansion
with nonnegative real coefficients, also after extension of scalars.

Blueprint: unitary_shimura.restricted_simple_expansion
-/
theorem restricted_expansion (b : R.Base) (f : Dual ℝ X → ℂ)
    (hf : (∀ y, f y = 0) ∨
      ∃ i, b.IsPos i ∧ ∃ a : ℝ, 0 ≤ a ∧ ∀ y, f y = (↑(a * y (R.root i)) : ℂ)) :
    ∃ c : b.support → ℝ, (∀ i, 0 ≤ c i) ∧
      ∀ y, f y = (↑(∑ i, c i * y (R.root i)) : ℂ) := by
  rcases hf with h | ⟨i,hi,a,ha,h⟩
  · exact ⟨0,fun _ ↦ le_rfl,fun y ↦ by simp [h]⟩
  obtain ⟨d,hd,he⟩ := positive_expansion hi
  refine ⟨fun i ↦ a * d i,fun i ↦ mul_nonneg ha (hd i),fun y ↦ ?_⟩
  simp only [h,he,map_sum,map_smul,smul_eq_mul,Finset.mul_sum,mul_assoc]

end

/-- Reality on the simple roots implies reality on every root.

Blueprint: unitary_shimura.restricted_simple_expansion
-/
theorem real_root_values [Finite η] [Φ.IsCrystallographic] (B : Φ.Base) (H : T)
    (hs : ∀ i ∈ B.support, ∃ r : ℝ, Φ.root i H = (r : ℂ))
    (j : η) : ∃ r : ℝ, Φ.root j H = (r : ℂ) := by
  have hp (i) (hi : B.IsPos i) : ∃ r : ℝ, Φ.root i H = (r : ℂ) := by
    refine hi.induction_on_add hs ?_
    intro l m n h hl hm
    obtain ⟨r,hr⟩ := hl
    obtain ⟨t,ht⟩ := hs m hm
    exact ⟨r+t,by rw [h,LinearMap.add_apply,hr,ht,Complex.ofReal_add]⟩
  let := Φ.indexNeg
  rcases Base.IsPos.or_neg B j with h | h
  · exact hp j h
  obtain ⟨r,hr⟩ := hp (-j) h
  change Φ.root (Φ.reflectionPerm j j) H = (r : ℂ) at hr
  rw [Φ.root_reflectionPerm,Φ.reflection_apply_self,LinearMap.neg_apply] at hr
  exact ⟨-r,by rw [Complex.ofReal_neg,← hr,neg_neg]⟩

end Langlands.RealCoveringGroups.StandardIntegral

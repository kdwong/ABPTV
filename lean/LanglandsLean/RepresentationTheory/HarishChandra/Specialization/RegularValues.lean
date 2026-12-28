import LanglandsLean.RepresentationTheory.HarishChandra.Families.RationalLinearSystem

/-! # Regular values of scalar coefficients -/

noncomputable section

namespace Langlands.HarishChandra

variable {Ω : Type*} (R : Subalgebra ℂ (Ω → ℂ)) (S : Set Ω) (x : Ω)

/-- A fraction agreeing with f on S after clearing denominators,
whose denominator does not vanish at x and whose value there is a.

Blueprint: harish_chandra.regular_values
-/
def HasRegularValue (f : Ω → ℂ) (a : ℂ) : Prop :=
  ∃ p ∈ R, ∃ q ∈ R, p x ≠ 0 ∧ (∀ z ∈ S, p z * f z = q z) ∧ p x * a = q x

namespace HasRegularValue

variable {R S x} {f g : Ω → ℂ} {a b : ℂ}

/-- Polynomial functions have their own values.

Blueprint: harish_chandra.regular_values
-/
theorem of_mem (hf : f ∈ R) : HasRegularValue R S x f (f x) :=
  ⟨1, R.one_mem, f, hf, one_ne_zero, fun _ _ ↦ one_mul _, one_mul _⟩

/-- Equality on the parameter set preserves the regular value.

Blueprint: harish_chandra.regular_values
-/
theorem congr (h : HasRegularValue R S x f a) (he : ∀ z ∈ S, f z = g z) :
    HasRegularValue R S x g a := by
  obtain ⟨p, hp, q, hq, hx, hf, ha⟩ := h
  exact ⟨p, hp, q, hq, hx, fun z hz ↦ by rw [← he z hz, hf z hz], ha⟩

/-- Zariski density at x is sufficient for uniqueness.

Blueprint: harish_chandra.regular_values
-/
theorem unique (h : HasRegularValue R S x f a) (h' : HasRegularValue R S x f b)
    (hd : ∀ p ∈ R, (∀ z ∈ S, p z = 0) → p x = 0) : a = b := by
  obtain ⟨p, hp, q, hq, hx, hf, ha⟩ := h
  obtain ⟨p', hp', q', hq', hx', hf', hb⟩ := h'
  have hz := hd (p' * q - p * q') (R.sub_mem (R.mul_mem hp' hq) (R.mul_mem hp hq')) (by
    intro z hz
    simp only [Pi.sub_apply, Pi.mul_apply, ← hf z hz, ← hf' z hz]
    ring)
  rw [Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, ← ha, ← hb] at hz
  apply mul_left_cancel₀ (mul_ne_zero hx hx')
  calc
    _ = p' x * (p x * a) := by ring
    _ = p x * (p' x * b) := sub_eq_zero.mp hz
    _ = _ := by ring

/-- Regular values respect addition.

Blueprint: harish_chandra.regular_values
-/
theorem add (h : HasRegularValue R S x f a) (k : HasRegularValue R S x g b) :
    HasRegularValue R S x (fun z ↦ f z + g z) (a + b) := by
  obtain ⟨p, hp, q, hq, hx, hf, ha⟩ := h
  obtain ⟨p', hp', q', hq', hx', hg, hb⟩ := k
  refine ⟨p*p', R.mul_mem hp hp', p'*q+p*q', R.add_mem (R.mul_mem hp' hq) (R.mul_mem hp hq'),
    mul_ne_zero hx hx', fun z hz ↦ ?_, ?_⟩
  · simp only [Pi.mul_apply, Pi.add_apply, ← hf z hz, ← hg z hz]
    ring
  · simp only [Pi.mul_apply, Pi.add_apply, ← ha, ← hb]
    ring

/-- Regular values respect multiplication.

Blueprint: harish_chandra.regular_values
-/
theorem mul (h : HasRegularValue R S x f a) (k : HasRegularValue R S x g b) :
    HasRegularValue R S x (fun z ↦ f z * g z) (a * b) := by
  obtain ⟨p, hp, q, hq, hx, hf, ha⟩ := h
  obtain ⟨p', hp', q', hq', hx', hg, hb⟩ := k
  refine ⟨p*p', R.mul_mem hp hp', q*q', R.mul_mem hq hq',
    mul_ne_zero hx hx', fun z hz ↦ ?_, ?_⟩
  · simp only [Pi.mul_apply, ← hf z hz, ← hg z hz]
    ring
  · simp only [Pi.mul_apply, ← ha, ← hb]
    ring

/-- Constants have the prescribed value.

Blueprint: harish_chandra.regular_values
-/
theorem const (a : ℂ) : HasRegularValue R S x (fun _ ↦ a) a :=
  of_mem (R.algebraMap_mem a)

/-- Regular values respect finite sums.

Blueprint: harish_chandra.regular_values
-/
theorem sum {ι : Type*} (s : Finset ι) (u : ι → Ω → ℂ) (v : ι → ℂ)
    (h : ∀ i ∈ s, HasRegularValue R S x (u i) (v i)) :
    HasRegularValue R S x (fun z ↦ ∑ i ∈ s, u i z) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (R := R) (S := S) (x := x) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

end HasRegularValue

end Langlands.HarishChandra

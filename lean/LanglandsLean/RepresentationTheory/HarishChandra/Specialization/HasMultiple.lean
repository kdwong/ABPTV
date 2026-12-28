import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.PreservesDivisibility

/-! # Scalar multiples with cancellable denominators -/

noncomputable section

namespace Langlands.HarishChandra

variable {Ω : Type*} (R : Subalgebra ℂ (Ω → ℂ)) (S : Set Ω) (x : Ω)
  (p m f : Ω → ℂ)

/-- After multiplication by a denominator preserving divisibility by p,
the given coefficient is a polynomial multiple of m on S.

Blueprint: harish_chandra.has_multiple
-/
def HasMultiple : Prop :=
  ∃ d, PreservesDivisibility R x p d ∧ ∃ b ∈ R, ∀ z ∈ S, d z * f z = m z * b z

variable {R S x p m f} {n g : Ω → ℂ}

namespace HasMultiple

/-- Only the values on S matter.

Blueprint: harish_chandra.has_multiple
-/
theorem congr (h : HasMultiple R S x p m f) (he : ∀ z ∈ S, f z = g z) :
    HasMultiple R S x p m g := by
  obtain ⟨d,hd,b,hb,h⟩ := h
  exact ⟨d,hd,b,hb,fun z hz ↦ by rw [← he z hz,h z hz]⟩

/-- The zero function is a multiple of every function.

Blueprint: harish_chandra.has_multiple
-/
theorem zero : HasMultiple R S x p m (fun _ ↦ 0) :=
  ⟨1,PreservesDivisibility.of_ne R.one_mem one_ne_zero,0,R.zero_mem,
    fun _ _ ↦ (mul_zero _).trans (mul_zero _).symm⟩

/-- Sums preserve a common factor.

Blueprint: harish_chandra.has_multiple
-/
theorem add (h : HasMultiple R S x p m f) (k : HasMultiple R S x p m g) :
    HasMultiple R S x p m (fun z ↦ f z + g z) := by
  obtain ⟨d,hd,b,hb,h⟩ := h
  obtain ⟨e,he,c,hc,k⟩ := k
  refine ⟨d*e,hd.mul he,b*e+c*d,R.add_mem (R.mul_mem hb he.1) (R.mul_mem hc hd.1),
    fun z hz ↦ ?_⟩
  simp only [Pi.mul_apply,Pi.add_apply,mul_add,← mul_assoc,← h z hz,← k z hz]
  ring

/-- Products multiply the factors.

Blueprint: harish_chandra.has_multiple
-/
theorem mul (h : HasMultiple R S x p m f) (k : HasMultiple R S x p n g) :
    HasMultiple R S x p (m*n) (fun z ↦ f z * g z) := by
  obtain ⟨d,hd,b,hb,h⟩ := h
  obtain ⟨e,he,c,hc,k⟩ := k
  refine ⟨d*e,hd.mul he,b*c,R.mul_mem hb hc,fun z hz ↦ ?_⟩
  simp only [Pi.mul_apply]
  rw [mul_mul_mul_comm,h z hz,k z hz,mul_mul_mul_comm]

/-- Finite sums preserve a common factor.

Blueprint: harish_chandra.has_multiple
-/
theorem sum {ι : Type*} (s : Finset ι) (u : ι → Ω → ℂ)
    (h : ∀ i ∈ s, HasMultiple R S x p m (u i)) :
    HasMultiple R S x p m (fun z ↦ ∑ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (R := R) (S := S) (x := x) (p := p) (m := m))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

/-- A common factor of the constant one cannot vanish at the point.

Blueprint: harish_chandra.has_multiple
-/
theorem one_of_constant (h : HasMultiple R S x p p (fun _ ↦ 1)) (hp : p ∈ R)
    (hs : ∀ y, ∀ q ∈ R, (∀ z ∈ S, q z = 0) → q y = 0) : p x ≠ 0 := by
  obtain ⟨d,hd,b,hb,he⟩ := h
  have ht (z) : d z * (1 : Ω → ℂ) z = p z * b z := by
    have := hs z _ (R.sub_mem hd.1 (R.mul_mem hp hb))
      (fun y hy ↦ sub_eq_zero.mpr ((mul_one _).symm.trans (he y hy)))
    exact (mul_one _).trans (sub_eq_zero.mp this)
  obtain ⟨a,_,c,_,ha,hc⟩ := hd.2 1 R.one_mem b hb ht
  intro hx
  exact ha (by simpa only [Pi.one_apply,mul_one,hx,zero_mul] using hc x)

end HasMultiple

/-- A regular value supplies a permitted denominator.

Blueprint: harish_chandra.has_multiple
-/
theorem HasRegularValue.hasMultiple {v : ℂ} (h : HasRegularValue R S x f v) :
    HasMultiple R S x p 1 f := by
  obtain ⟨d,hd,b,hb,hn,he,_⟩ := h
  exact ⟨d,PreservesDivisibility.of_ne hd hn,b,hb,fun z hz ↦ (he z hz).trans (one_mul _).symm⟩

end Langlands.HarishChandra

import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularValues

/-! # Linear systems over functions regular at a point -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {Ω : Type*} {R : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω} {y : Ω}

/-- Cancellation is valid without discarding any points of S, even
if the function being cancelled has zeros on S.

Blueprint: harish_chandra.regular_at_point
-/
theorem HasRegularValue.cancel {f g h : Ω → ℂ} {a b c : ℂ}
    (hf : HasRegularValue R S y f a) (hh : HasRegularValue R S y h c)
    (ha : a ≠ 0) (he : ∀ z ∈ S, f z * g z = h z) (hv : a * b = c) :
    HasRegularValue R S y g b := by
  obtain ⟨p,hp,q,hq,hy,h₁,h₂⟩ := hf
  obtain ⟨r,hr,s,hs,hy',h₃,h₄⟩ := hh
  refine ⟨q*r,R.mul_mem hq hr,p*s,R.mul_mem hp hs,?_,?_,?_⟩
  · rw [Pi.mul_apply,← h₂]
    exact mul_ne_zero (mul_ne_zero hy ha) hy'
  · intro z hz
    rw [Pi.mul_apply,Pi.mul_apply,← h₁ z hz,← h₃ z hz,← he z hz]
    ring
  · rw [Pi.mul_apply,Pi.mul_apply,← h₂,← h₄,← hv]
    ring

/-- Functions with a regular value equal to their specified value.

Blueprint: harish_chandra.regular_at_point
-/
def regularAtPoint (R : Subalgebra ℂ (Ω → ℂ)) (S : Set Ω) (y : Ω) :
    Subalgebra ℂ (Ω → ℂ) where
  carrier := {f | HasRegularValue R S y f (f y)}
  mul_mem' := fun {f g} hf hg ↦ HasRegularValue.mul (f := f) (g := g) hf hg
  add_mem' := fun {f g} hf hg ↦ HasRegularValue.add (f := f) (g := g) hf hg
  zero_mem' := HasRegularValue.const 0
  one_mem' := HasRegularValue.const 1
  algebraMap_mem' := fun c ↦ HasRegularValue.const c

/-- Evaluate a linear form on the solution of an arbitrarily large
system with finitely many unknowns and trivial kernel at y.

Blueprint: harish_chandra.regular_at_point
-/
theorem regular_solution {ι E : Type*} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
    (hy : y ∈ S) (l : ι → Ω → Dual ℂ E)
    (hl : ∀ i v, (fun z ↦ l i z v) ∈ regularAtPoint R S y)
    (h₀ : ∀ v, (∀ i, l i y v = 0) → v = 0)
    (b : ι → Ω → ℂ) (hb : ∀ i, b i ∈ regularAtPoint R S y)
    (v : Ω → E) (hv : ∀ z ∈ S, ∀ i, l i z (v z) = b i z)
    (h : Ω → Dual ℂ E) (hh : ∀ w, (fun z ↦ h z w) ∈ regularAtPoint R S y) :
    (fun z ↦ h z (v z)) ∈ regularAtPoint R S y := by
  obtain ⟨p,hp,q,hq,hp₀,he⟩ := rational_linear_system (regularAtPoint R S y) S y
    l hl h₀ b hb (fun _ ↦ 1) v (fun z hz i ↦ (hv z hz i).trans (mul_one _).symm) h hh
  have hs (z) (hz : z ∈ S) : p z * h z (v z) = q z := (he z hz).trans (mul_one _)
  exact HasRegularValue.cancel (R := R) (S := S) (y := y) (f := p) (h := q) (g := fun z ↦ h z (v z))
    (a := p y) (c := q y) hp hq hp₀ hs (hs y hy)

end Langlands.HarishChandra

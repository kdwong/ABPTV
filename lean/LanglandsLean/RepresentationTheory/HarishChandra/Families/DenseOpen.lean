import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericAlong

/-! # Genericity after deleting a hypersurface -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
  {a : Ω} {S : Set Ω}

local notation "R" => Algebra.adjoin ℂ (Set.range (fun l : Dual ℂ Ω ↦ (l : Ω → ℂ)))

/-- Remove the zero set of one nonzero polynomial.

Blueprint: harish_chandra.dense_open
-/
theorem IsGenericAlong.dense_open (h : IsGenericAlong a S)
    {d : Ω → ℂ} (hd : d ∈ R) {x : Ω} (hx : d x ≠ 0)
    (y : Ω) (f : Ω → ℂ) (hf : f ∈ R)
    (hz : ∀ z ∈ S ∩ {z | d z ≠ 0}, f z = 0) : f y = 0 := by
  have hp (z : Ω) : (d * f) z = 0 := by
    refine h.dense z _ ((R).mul_mem hd hf) fun w hw ↦ ?_
    rw [Pi.mul_apply]
    by_cases hw' : d w = 0
    · rw [hw',zero_mul]
    rw [hz w ⟨hw,hw'⟩,mul_zero]
  have hfin : {t : ℂ | d (y + t • (x - y)) = 0}.Finite := by
    by_contra h'
    have he := zero_on_infinite_line h' 1 _ (polynomial_along d hd y (x-y)) fun _ ht ↦ ht
    exact hx (by simpa [add_comm y] using he)
  have he := zero_on_infinite_line (complement_infinite hfin.countable) 0 _
    (polynomial_along f hf y (x-y)) fun t ht ↦ (mul_eq_zero.mp (hp _)).resolve_left ht
  simpa only [zero_smul,add_zero] using he

end Langlands.HarishChandra

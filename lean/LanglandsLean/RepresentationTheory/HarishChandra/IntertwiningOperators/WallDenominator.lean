import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.PreservesDivisibility
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.HyperplaneDivisor
import LanglandsLean.RepresentationTheory.HarishChandra.Families.LinePullback

/-! # Denominators in a single wall coordinate -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
local notation "𝓟" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ Ω ↦ (b : Ω → ℂ)))
local notation "𝓛" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ ℂ ↦ (b : ℂ → ℂ)))

variable {L : Dual ℂ Ω} {w x : Ω} {p : Ω → ℂ}
  (hw : L w = 1) (hp : p ∈ Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ Ω ↦ (b : Ω → ℂ)))) (hn : ∃ y, L y = L x ∧ p y ≠ 0)

include hw hp hn

/-- The wall equation preserves divisibility by a polynomial which
is not identically zero on the wall.

Blueprint: harish_chandra.wall_denominator
-/
theorem wall_linear :
    PreservesDivisibility 𝓟 x p (fun y ↦ L y - L x) := by
  let d := fun y ↦ L y - L x
  have hd : d ∈ 𝓟 :=
    (𝓟).sub_mem (Algebra.subset_adjoin ⟨L,rfl⟩) ((𝓟).algebraMap_mem (L x))
  refine ⟨hd,fun f hf g hg he ↦ ?_⟩
  obtain ⟨q,hq,h⟩ := hyperplane_divisor hw hg
    (hyperplane_nonzero hp hg hn fun y hy ↦ by
      rw [← he]
      change (L y - L x) * f y = 0
      rw [hy,sub_self,zero_mul])
  refine ⟨1,(𝓟).one_mem,q,hq,one_ne_zero,fun z ↦ ?_⟩
  have hi : IsGenericAlong w {y | L y ≠ L x} := by
    intro y
    refine (Set.countable_singleton (L x - L y)).mono fun t ht ↦ ?_
    have hh : L (y + t • w) = L x := not_not.mp ht
    rw [map_add,map_smul,hw,smul_eq_mul,mul_one,add_comm] at hh
    exact eq_sub_of_add_eq hh
  have hz := hi.dense z (f - p * q) ((𝓟).sub_mem hf ((𝓟).mul_mem hp hq)) (by
    intro y hy
    apply sub_eq_zero.mpr
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show L y ≠ L x from hy))
    rw [he,h,Pi.mul_apply]
    ring)
  exact (one_mul _).trans (sub_eq_zero.mp hz)

open Polynomial

/-- Pulling back any nonzero one variable polynomial in this
coordinate still allows cancellation at the point.

Blueprint: harish_chandra.wall_denominator
-/
theorem wall_denominator {q : ℂ → ℂ} (hq : q ∈ 𝓛) {t : ℂ} (ht : q t ≠ 0) :
    PreservesDivisibility 𝓟 x p (q ∘ L) := by
  obtain ⟨r,hr⟩ := (mem_polynomial_line q).mp hq
  have hr' : r ≠ 0 := by
    intro he
    exact ht (by rw [hr,he,eval_zero])
  obtain ⟨s,he,hs⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr' (L x)
  let b := fun a : ℂ ↦ s.eval a
  have hb := polynomial_pullback L b ((mem_polynomial_line b).mpr ⟨s,fun _ ↦ rfl⟩)
  have hx : (b ∘ L) x ≠ 0 := fun h ↦ hs (dvd_iff_isRoot.mpr h)
  have h := ((wall_linear hw hp hn).pow (rootMultiplicity (L x) r)).mul
    (PreservesDivisibility.of_ne hb hx)
  refine h.congr fun y ↦ ?_
  change (L y - L x) ^ rootMultiplicity (L x) r * s.eval (L y) = q (L y)
  rw [hr]
  conv_rhs => rw [he,eval_mul,eval_pow,eval_sub,eval_X,eval_C]

end Langlands.HarishChandra

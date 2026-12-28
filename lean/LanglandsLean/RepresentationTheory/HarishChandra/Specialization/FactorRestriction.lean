import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.CoefficientFactor
import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericAlong

/-! # Restriction to lines in the zero set of a common factor -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
local notation "𝓟" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ Ω ↦ (b : Ω → ℂ)))
local notation "𝓛" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ ℂ ↦ (b : ℂ → ℂ)))

variable {ι K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}
  {α : ι → Dual ℂ Ω} {x w : Ω} {I J : Finset ι}
  {A B : Ω → ρ.IntertwiningMap ρ}

/-- Coefficients vanish on a line in the divisor of a common factor,
up to countably many exceptional values.

Blueprint: harish_chandra.factor_restriction
-/
theorem IsCoefficientFactor.vanishes_along {S U : Set Ω} {p : Ω → ℂ}
    (h : IsCoefficientFactor 𝓟 S x p A)
    (hp : p ∈ 𝓟) (hd : ∀ y, ∀ f ∈ 𝓟, (∀ z ∈ S, f z = 0) → f y = 0)
    (hs : S ⊆ U) (hA : HasOperatorValue 𝓟 U x A (A x))
    {y : Ω} (hu : {t : ℂ | x + t • y ∉ U}.Countable) (hz : ∀ t : ℂ, p (x + t • y) = 0)
    (v : V) (f : Dual ℂ V) :
    {t : ℂ | f (A (x + t • y) v) ≠ 0}.Countable := by
  obtain ⟨a,ha,g,hg,hn,he⟩ := h v f
  obtain ⟨d,hD,b,hb,hm,hb',_⟩ := hA v f
  have ht (z) : a z * b z = p z * g z * d z := by
    apply sub_eq_zero.mp
    apply hd z (a*b-p*g*d) ((𝓟).sub_mem ((𝓟).mul_mem ha hb)
      ((𝓟).mul_mem ((𝓟).mul_mem hp hg) hD))
    intro z hzs
    rw [Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,← hb' z (hs hzs),← he z hzs]
    ring
  have hq : {t : ℂ | (a*d) (x + t • y) = 0}.Finite := by
    by_contra hi
    have h₀ := zero_on_infinite_line hi 0 _ (polynomial_along _ ((𝓟).mul_mem ha hD) x y)
      (fun _ ht ↦ ht)
    exact mul_ne_zero hn hm (by simpa using h₀)
  refine (hu.union hq.countable).mono fun t htf ↦ or_iff_not_imp_left.mpr fun ht' ↦ ?_
  have he' := ht (x + t • y)
  rw [hz,zero_mul,zero_mul,← hb' _ (not_not.mp ht'),← mul_assoc] at he'
  exact (mul_eq_zero.mp he').resolve_right htf

/-- For a countably spanned admissible compact representation it suffices
to test countable support on scalar coefficients.

Blueprint: harish_chandra.factor_restriction
-/
theorem countable_support_of_coefficients {T : Type*} (hG : G.IsReductive)
    (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)
    (hc : ∃ S : Set V, S.Countable ∧ Submodule.span ℂ S = ⊤)
    (F : T → ρ.IntertwiningMap ρ)
    (h : ∀ v (f : Dual ℂ V), {t | f (F t v) ≠ 0}.Countable) :
    {t | F t ≠ 0}.Countable := by
  have hv (v) : {t | F t v ≠ 0}.Countable := by
    obtain ⟨U,hU,he⟩ := finite_images hG ha hr v
    obtain ⟨n,e,l,hv,_⟩ := finite_expansion (fun t ↦ F t v)
      ⟨U,hU,fun t ↦ he (F t)⟩ 0
    refine (Set.countable_iUnion fun i ↦ h v (l i)).mono fun t ht ↦ ?_
    by_contra hn
    have hz (i : Fin n) : l i (F t v) = 0 :=
      not_ne_iff.mp (fun h' ↦ hn (Set.mem_iUnion.mpr ⟨i,h'⟩))
    exact ht (by simpa only [hz,zero_smul,Finset.sum_const_zero] using hv t)
  obtain ⟨S,hS,hs⟩ := hc
  refine (hS.biUnion fun v _ ↦ hv v).mono fun t ht ↦ ?_
  by_contra hn
  have hk : Submodule.span ℂ S ≤ LinearMap.ker (F t).toLinearMap := by
    refine Submodule.span_le.mpr fun v hvs ↦ ?_
    exact not_ne_iff.mp (fun h' ↦ hn (Set.mem_biUnion hvs h'))
  rw [hs] at hk
  exact ht (DFunLike.ext _ _ fun v ↦ hk (Submodule.mem_top (x := v)))

end Langlands.HarishChandra

import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardRatios
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.OperatorValue
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.HasMultiple

/-! # A common factor at a zero of a regular family -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module

namespace Langlands.HarishChandra

variable {K V Ω : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}

/-- Every coefficient is a multiple of p, with its own denominator
nonzero at the point of specialization.

Blueprint: harish_chandra.coefficient_factor
-/
def IsCoefficientFactor (R : Subalgebra ℂ (Ω → ℂ)) (S : Set Ω) (x : Ω)
    (p : Ω → ℂ) (A : Ω → ρ.IntertwiningMap ρ) : Prop :=
  ∀ v (f : Dual ℂ V), ∃ a ∈ R, ∃ b ∈ R, a x ≠ 0 ∧
    ∀ z ∈ S, a z * f (A z v) = p z * b z

variable {R : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω} {x : Ω} {p : Ω → ℂ}
  {A : Ω → ρ.IntertwiningMap ρ}

/-- Denominators which do not vanish at x allow cancellation.

Blueprint: harish_chandra.coefficient_factor
-/
theorem IsCoefficientFactor.multiple (h : IsCoefficientFactor R S x p A)
    (v : V) (f : Dual ℂ V) :
    HasMultiple R S x p p (fun z ↦ f (A z v)) := by
  obtain ⟨a,ha,b,hb,hn,he⟩ := h v f
  exact ⟨a,PreservesDivisibility.of_ne ha hn,b,hb,he⟩

set_option maxHeartbeats 750000 in
/-- At an extremal one-dimensional Hom space, a zero of an
intertwining family gives a common factor of all coefficients.

Blueprint: harish_chandra.coefficient_factor
-/
theorem coefficient_factor {D : Type*} [Monoid D] (hG : G.IsReductive) (h : G.IsRational ρ)
    (ha : G.FiniteMultiplicities ρ)
    (π σ : Ω → Representation ℂ D V)
    (hπ : ∀ d v (a : Dual ℂ V), (fun z ↦ a (π z d v)) ∈ R)
    (hσ : ∀ d v (a : Dual ℂ V), (fun z ↦ a (σ z d v)) ∈ R)
    (L : (π x).IntertwiningMap (σ x))
    (hk : IsGreatest {C : Subrepresentation (π x) | C ≠ ⊤} (L.ker _ _))
    (hi : IsLeast {C : Subrepresentation (σ x) | C ≠ ⊥} (L.range _ _))
    (hl : ∀ F : (π x).IntertwiningMap (σ x), ∃! c : ℂ, F = c • L)
    (B : ρ.IntertwiningMap ρ) (hB : ∀ v, B v = L v)
    (hx : A x = 0) (ht : ∀ z ∈ S, ∀ d v, A z (π z d v) = σ z d (A z v))
    (hA : HasOperatorValue R S x A 0) :
    ∃ p ∈ R, p x = 0 ∧ IsCoefficientFactor R S x p A := by
  classical
  obtain ⟨u,f,hf⟩ : ∃ u, ∃ f : Dual ℂ V, f (L u) ≠ 0 := by
    by_contra! he
    exact hk.1 (top_unique fun v _ ↦ (Module.forall_dual_apply_eq_zero_iff ℂ _).mp (he v))
  let T := fun z ↦ if z = x then B else A z
  have he (z) (hz : z ∈ S) (d v) : T z (π z d v) = σ z d (T z v) := by
    by_cases h : z = x
    · subst z
      simp only [T,if_true,hB]
      exact L.isIntertwining _ _ d v
    · simp only [T,if_neg h,ht z hz]
  have hh := standard_ratios hG h ha R S x π σ hπ hσ L hk hi hl T
    he (by simpa [T] using hB) u f hf
  obtain ⟨a,ha',p,hp,hn,hu,hu'⟩ := hA u f
  refine ⟨p,hp,by simpa using hu'.symm,fun v g ↦ ?_⟩
  obtain ⟨d,hd,r,hr,h₀,heq⟩ := hh v g
  refine ⟨a*d,R.mul_mem ha' hd,r,hr,mul_ne_zero hn h₀,fun z hz ↦ ?_⟩
  have hh' := heq z hz
  by_cases hzx : z = x
  · subst z
    simp [hx,← hu x hz]
  rw [show T z = A z from if_neg hzx] at hh'
  rw [Pi.mul_apply,mul_assoc,hh',← hu z hz]
  ring

end Langlands.HarishChandra

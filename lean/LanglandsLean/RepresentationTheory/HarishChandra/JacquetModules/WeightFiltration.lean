import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CokernelExponent
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEigenforms

/-! # Real parts of exponents in the torsion dual -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Ordinary contragredient weights in the nilradical torsion space.

Blueprint: harish_chandra.weight_filtration
-/
def exponents (A : End ℂ V) (N : Set (End ℂ V)) : Set ℂ :=
  {η | ∃ f ∈ torsion N, f ≠ 0 ∧ ∀ v, f (A v) = -η • f v}

/-- A finite filtration with prescribed real parts on the successive quotients.
The initial term annihilates U.

Blueprint: harish_chandra.weight_filtration
-/
def HasWeightFiltration (A : End ℂ V) (N : Set (End ℂ V)) (U : Submodule ℂ V)
    (S : Set ℝ) : Prop :=
  ∃ (F : ℕ → Submodule ℂ (Dual ℂ V)) (s : ℕ), Monotone F ∧ F s = torsion N ∧
    (∀ i ≤ s, ∀ f ∈ F i, -A.dualMap f ∈ F i) ∧
    (∀ f ∈ F 0, ∀ v ∈ U, f v = 0) ∧
    ∀ i < s, F (i+1) ≤ F i ⊔ Submodule.span ℂ {f | ∃ μ : ℂ, μ.re ∈ S ∧
      ∃ m : ℕ, ((-A.dualMap - μ • (1 : End ℂ (Dual ℂ V))) ^ m) f ∈ F i}

namespace HasWeightFiltration

variable {A : End ℂ V} {N : Set (End ℂ V)} {U : Submodule ℂ V}
  {S : Set ℝ} {b : ℝ}

/-- Convert a bound on the real parts to the polynomial test on each term.

Blueprint: harish_chandra.weight_filtration
-/
theorem below (h : HasWeightFiltration A N U S) (hb : ∀ r ∈ S, r < b) :
    ∃ (F : ℕ → Submodule ℂ (Dual ℂ V)) (s : ℕ), torsion N ≤ F s ∧
      (∀ f ∈ F 0, ∀ v ∈ U, f v = 0) ∧
      ∀ i < s, F (i+1) ≤ Submodule.span ℂ {f | ∃ μ : ℂ, μ.re < b ∧
        ∃ m : ℕ, ((-A.dualMap - μ • (1 : End ℂ (Dual ℂ V))) ^ m) f ∈ F i} := by
  obtain ⟨F,s,_,he,_,h₀,hs⟩ := h
  refine ⟨F,s,he.ge,h₀,fun i hi ↦ (hs i hi).trans (sup_le ?_ (Submodule.span_mono ?_))⟩
  · intro f hf
    refine Submodule.subset_span ⟨b-1, ?_, 0, by rw [pow_zero, End.one_apply]; exact hf⟩
    rw [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    exact sub_lt_self _ one_pos
  · rintro f ⟨μ,hm,hf⟩
    exact ⟨μ,hb _ hm,hf⟩

/-- The order-zero term gives no exponent on the quotient.

Blueprint: harish_chandra.weight_filtration
-/
theorem quotient {X Z E B : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup E] [Module ℂ E]
    {σ : B → End ℂ V} {τ : B → End ℂ Z} {R : Set B} {a : B}
    {e : V →ₗ[ℂ] E} (h : HasWeightFiltration (σ a) (σ '' R) (LinearMap.ker e) S)
    (hb : ∀ r ∈ S, r < b) (T : X →ₗ[ℂ] V) (q : V →ₗ[ℂ] Z)
    (hq : Function.Surjective q) (hT : ∀ x, q (T x) = 0) (he : Function.Surjective (e.comp T))
    (ha : ∀ v ∈ LinearMap.ker e, σ a v ∈ LinearMap.ker e)
    (hc : ∀ Y v, q (σ Y v) = τ Y (q v))
    {η : ℂ} (hη : η ∈ exponents (τ a) (τ '' R)) : η.re < b := by
  obtain ⟨F,s,hF,h₀,hs⟩ := h.below hb
  obtain ⟨g,⟨k,hk⟩,hg,hw⟩ := hη
  apply cokernel_exponent T q e hq hT he ha F s hF h₀ hs hg
  · exact ⟨k,fun _ hv ↦ hk _ (map_power hc k hv)⟩
  · intro v
    rw [LinearMap.comp_apply, hc, hw]
    rfl

/-- With zero initial term the ordinary eigenforms vanish at the threshold.

Blueprint: harish_chandra.weight_filtration
-/
theorem vanishing {Γ : Type*} [Monoid Γ] {π : Representation ℂ Γ V}
    {R : Set Γ} {a : Γ} {χ : ℂ} (h : HasWeightFiltration (π a) (π '' R) ⊤ S)
    (hb : ∀ r ∈ S, r < -χ.re) : eigenforms π R a χ = ⊥ := by
  obtain ⟨F,s,hF,h₀,hs⟩ := h.below hb
  apply eigenforms_zero F s hF _ hs
  exact bot_unique fun g hg ↦ show g = 0 from
    LinearMap.ext fun v ↦ h₀ g hg v Submodule.mem_top

end HasWeightFiltration

end Langlands.HarishChandra.Jacquet

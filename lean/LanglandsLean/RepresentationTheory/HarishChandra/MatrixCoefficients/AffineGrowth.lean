import LanglandsLean.RepresentationTheory.HarishChandra.Asymptotics.IteratedMonomial
import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.BoundedGenerators
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-! # Uniform exponential bounds for first-order operators on an affine algebra -/

open Filter Topology

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {R : Type*} [CommRing R] [Algebra ℂ R] {S : Set R}

/-- For a given degree bound and coefficient bound the radius is independent of f.

Blueprint: harish_chandra.affine_growth
-/
theorem affine_decay {T : End ℂ R}
    (hT : ∀ x y, T (x*y) = (T x - x * T 1)*y + x*T y)
    {d : ℕ} {C : ℝ} (hC : 1 ≤ C) (h₁ : PolynomialEstimate S (T 1) d C)
    (hs : ∀ x ∈ S, PolynomialEstimate S (T x - x * T 1) d C)
    (p : Seminorm ℂ R) (hp : ∀ w : List R, (∀ x ∈ w, x ∈ S) → p w.prod ≤ 1)
    (hS : Algebra.adjoin ℂ S = ⊤) (f : R) :
    let r := 1/(2*((d : ℝ)+1)*C)
    Tendsto (fun n : ℕ ↦ (r / ((n+1 : ℕ) : ℝ))^(n+1) * p ((T^(n+1)) f))
      atTop (𝓝 0) := by
  intro r
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨m,B,hB,hf⟩ := polynomial_majorant hS f
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (1:ℝ)/2 by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hlim' := hlim.const_mul B
  rw [mul_zero] at hlim'
  refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (by positivity)
    (apply_nonneg _ _)) ?_ hlim'
  filter_upwards [eventually_ge_atTop m] with n hn
  let k := n+1
  have hk : 0 < (k : ℝ) := by unfold k; positivity
  let b := (k : ℝ) * ((d : ℝ)+1) * C
  have hb : 0 < b := by unfold b; positivity
  have hq (w : List R) (hw : ∀ x ∈ w, x ∈ S) (hl : w.length ≤ m) :
      (p.comp (T^k)) w.prod ≤ b^k := by
    refine (iterated_monomial hT hC h₁ hs p hp k w hw).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ hC₀.le) _)
    rw [mul_add,mul_one]
    exact_mod_cast (show w.length + k*d + 1 ≤ k*d+k by unfold k; omega)
  have hf' : p ((T^k) f) ≤ B * b^k := hf _ _ (by positivity) hq
  have heq : r / (k : ℝ) * b = 1/2 := by
    unfold r b
    field_simp
  change (r / (k : ℝ))^k * _ ≤ B * ((1:ℝ)/2)^k
  refine (mul_le_mul_of_nonneg_left hf' (by positivity)).trans ?_
  rw [mul_left_comm,← mul_pow,heq]

/-- Uniform growth on all elements of a finite type algebra for finitely
many first-order operators.

Blueprint: harish_chandra.affine_growth
-/
theorem affine_growth (h : Algebra.FiniteType ℂ R)
    {p : Seminorm ℂ R} (h₁ : p 1 ≤ 1) (hm : ∀ x y, p (x*y) ≤ p x * p y)
    {ι : Type*} [Finite ι] (T : ι → End ℂ R)
    (hT : ∀ i x y, T i (x*y) = (T i x - x * T i 1)*y + x*T i y) :
    ∃ r : ℝ, 0 < r ∧ ∀ i f,
      Tendsto (fun n : ℕ ↦ (r / ((n+1 : ℕ) : ℝ))^(n+1) * p (((T i)^(n+1)) f))
        atTop (𝓝 0) := by
  obtain ⟨S,hf,hs,hp⟩ := bounded_generators h p
  let F := fun t : ι × R ↦ T t.1 t.2 - t.2 * T t.1 1
  let G := fun i ↦ T i 1
  have hL := (Set.finite_range G).union (((Set.finite_univ : (Set.univ : Set ι).Finite).prod
    hf).image F)
  obtain ⟨d,C,hC,hb⟩ := finite_majorant hs hL
  have : 0 < C := zero_lt_one.trans_le hC
  refine ⟨1/(2*((d : ℝ)+1)*C),by positivity,fun i ↦ affine_decay (hT i) hC
    (hb _ (.inl (Set.mem_range_self i))) (fun x hx ↦ hb _ (.inr ⟨(i,x),⟨trivial,hx⟩,rfl⟩))
    p (bounded_monomials h₁ hm hp) hs⟩

end Langlands.HarishChandra.Jacquet

import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.AffineGrowth
import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.GraphSeminorm

/-! # The graph seminorm for coefficients in an affine algebra -/

noncomputable section

open Module Filter Topology

namespace Langlands.HarishChandra.Jacquet

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι]
    {A : End ℂ V} {p : Seminorm ℂ V} {B : ι → End ℂ V} {α : ι → ℝ}

variable {R : Type*} [CommRing R] [Algebra ℂ R]
    {F : V →ₗ[ℂ] R} {T : End ℂ R}

omit [Fintype ι] in
/-- Powers of a grading applied before a derivative.

Blueprint: harish_chandra.graph_growth
-/
theorem shift_graph (hF : ∀ x, F (A x) = T (F x))
    (hB : ∀ i v, B i (A v) = A (B i v) + (α i : ℂ) • B i v)
    (i : ι) (n : ℕ) (v : V) :
    F (B i ((A^n) v)) = ((T + (α i : ℂ) • (1 : End ℂ R))^n) (F (B i v)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' (T + _),End.mul_apply,End.mul_apply,hB,map_add,hF,map_smul,ih]
    rfl

/-- A uniform radius for all vectors and for their specified derivatives.

Blueprint: harish_chandra.graph_growth
-/
theorem graph_growth (h : Algebra.FiniteType ℂ R)
    {q : Seminorm ℂ R} (h₁ : q 1 ≤ 1) (hm : ∀ x y, q (x*y) ≤ q x * q y)
    (hT : ∀ x y, T (x*y) = (T x - x * T 1)*y + x*T y)
    (hF : ∀ x, F (A x) = T (F x))
    (hB : ∀ i v, B i (A v) = A (B i v) + (α i : ℂ) • B i v) :
    ∃ r : ℝ, 0 < r ∧ ∀ v,
      Tendsto (fun n : ℕ ↦ (r / ((n+1 : ℕ) : ℝ))^(n+1) *
        graphSeminorm (q.comp F) B ((A^(n+1)) v)) atTop (𝓝 0) := by
  let D : Option ι → End ℂ R := fun i ↦
    match i with
    | none => T
    | some i => T + (α i : ℂ) • (1 : End ℂ R)
  have hD (i) (x y : R) : D i (x*y) = (D i x - x*D i 1)*y + x*D i y := by
    cases i with
    | none => exact hT x y
    | some i =>
      simp only [D,LinearMap.add_apply,LinearMap.smul_apply,End.one_apply,hT]
      simp only [Algebra.smul_def]
      ring
  obtain ⟨r,hr,hg⟩ := affine_growth h h₁ hm D hD
  refine ⟨r,hr,fun v ↦ ?_⟩
  have he (n : ℕ) : F ((A^n) v) = ((D none)^n) (F v) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_succ' (D none),End.mul_apply,End.mul_apply,hF,ih]
  have hs := tendsto_finsetSum Finset.univ (fun i _ ↦ hg (some i) (F (B i v)))
  have hl := (hg none (F v)).add hs
  simp only [Finset.sum_const_zero,add_zero] at hl
  refine hl.congr' (Eventually.of_forall fun n ↦ ?_)
  change _ = _ * (q (F _) + ∑ i, q (F (B i ((A^(n+1)) v))))
  rw [mul_add,Finset.mul_sum,he]
  simp only [shift_graph hF hB]
  rfl

end Langlands.HarishChandra.Jacquet

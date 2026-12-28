import LanglandsLean.RepresentationTheory.HarishChandra.Asymptotics.PolynomialEstimate

/-! # A single differentiation of a monomial -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {R : Type*} [CommRing R] [Algebra ℂ R] {S : Set R}

/-- A first-order differentiation costs at most the number of factors plus one.

Blueprint: harish_chandra.monomial_derivative
-/
theorem monomial_derivative {T : End ℂ R}
    (hT : ∀ x y, T (x*y) = (T x - x * T 1)*y + x*T y)
    {d : ℕ} {C : ℝ} (h₁ : PolynomialEstimate S (T 1) d C)
    (hs : ∀ x ∈ S, PolynomialEstimate S (T x - x * T 1) d C)
    (q : Seminorm ℂ R) {t : ℝ} (ht : 0 ≤ t) (w : List R)
    (hw : ∀ x ∈ w, x ∈ S)
    (hq : ∀ v : List R, (∀ x ∈ v, x ∈ S) → v.length ≤ w.length + d → q v.prod ≤ t) :
    q (T w.prod) ≤ (w.length + 1 : ℝ) * C * t := by
  have hp (f) (hf : PolynomialEstimate S f d C) (u : List R)
      (hu : ∀ x ∈ u, x ∈ S) (hul : u.length ≤ w.length) : q (u.prod * f) ≤ C * t := by
    refine hf (q.comp (LinearMap.mulLeft ℂ u.prod)) t ht (fun v hv hl ↦ ?_)
    have hm : ∀ x ∈ u ++ v, x ∈ S := fun x hx ↦
      (List.mem_append.mp hx).elim (hu x) (hv x)
    have h := hq (u ++ v) hm (by rw [List.length_append]; omega)
    rwa [List.prod_append] at h
  have aux (v u : List R) (hv : ∀ x ∈ v, x ∈ S) (hu : ∀ x ∈ u, x ∈ S)
      (hvu : v.length + u.length ≤ w.length) :
      q (u.prod * T v.prod) ≤ (v.length + 1 : ℝ) * C * t := by
    induction v generalizing u with
    | nil =>
      simpa only [List.length_nil, Nat.cast_zero,zero_add,one_mul,List.prod_nil] using
        hp _ h₁ u hu (by simpa using hvu)
    | cons x v ih =>
      have hx := hv x (List.mem_cons_self ..)
      have hv' : ∀ a ∈ v, a ∈ S := fun a ha ↦ hv a (List.mem_cons_of_mem _ ha)
      rw [List.length_cons] at hvu
      have hb := hp _ (hs x hx) (u ++ v) (fun a ha ↦
        (List.mem_append.mp ha).elim (hu a) (hv' a)) (by rw [List.length_append]; omega)
      have hi := ih (x :: u) hv' (by simpa using And.intro hx hu)
        (by rw [List.length_cons]; omega)
      rw [List.prod_append] at hb
      rw [List.prod_cons] at hi
      rw [List.prod_cons,hT,mul_add,← mul_assoc u.prod x,mul_comm u.prod x,
        mul_comm _ v.prod,← mul_assoc]
      refine (map_add_le_add q _ _).trans ((add_le_add hb hi).trans ?_)
      rw [List.length_cons,Nat.cast_succ]
      exact le_of_eq (by ring)
  simpa only [List.prod_nil,one_mul] using aux w [] hw (by simp) (by simp)

end Langlands.HarishChandra.Jacquet

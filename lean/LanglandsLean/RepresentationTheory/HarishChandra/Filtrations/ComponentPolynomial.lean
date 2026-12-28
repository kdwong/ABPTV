import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CompletedGrading

/-! # Grading polynomials on the successive quotients of the completion -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : End ℂ V} {N : Set (End ℂ V)} (ha : ∀ n, power N n ≤ (power N n).comap A)
  {z : completion N}

/-- Component maps intertwine every polynomial in the grading.

Blueprint: harish_chandra.component_polynomial
-/
theorem component_polynomial (p : Polynomial ℂ) {j : ℕ} {v : V}
    (hv : (power N j).mkQ v = component N j z) :
    (power N j).mkQ (aeval A p v) =
      component N j (aeval (completedGrading ha) p z) := by
  let B := (power N j).mapQ (power N j) A (ha j)
  have h₁ (x) : (power N j).mkQ (A x) = B ((power N j).mkQ x) := rfl
  have h₂ (x) : component N j (completedGrading ha x) = B (component N j x) := rfl
  rw [polynomial_intertwine h₁,polynomial_intertwine h₂,hv]

/-- Coprimality with an annihilator of the next layer forces
a vanishing component to remain zero one step further.

Blueprint: harish_chandra.component_polynomial
-/
theorem component_zero_step {d q : Polynomial ℂ} {j : ℕ}
    (hd : aeval (completedGrading ha) d z = 0)
    (hc : IsCoprime d q) (hq : ∀ v ∈ power N j, aeval A q v ∈ power N (j+1))
    (hz : component N j z = 0) : component N (j+1) z = 0 := by
  obtain ⟨v,hv⟩ := (power N (j+1)).mkQ_surjective (component N (j+1) z)
  have hw : v ∈ power N j := by
    have h := compatible z (Nat.le_succ j)
    rw [← hv,Submodule.factor_mk,hz] at h
    exact (Submodule.Quotient.mk_eq_zero _).mp h
  have hu : aeval A d v ∈ power N (j+1) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    rw [← Submodule.mkQ_apply,component_polynomial ha d hv,hd,map_zero]
  obtain ⟨r,s,he⟩ := hc
  rw [← hv]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have h (v) : aeval A (r*d+s*q) v = v := by rw [he,map_one, End.one_apply]
  rw [← h v,map_add,map_mul,map_mul,LinearMap.add_apply,End.mul_apply,End.mul_apply]
  exact (power N (j+1)).add_mem
    (polynomial_mem (A := A) (S := power N (j+1)) (fun _ hx ↦ ha (j+1) hx) r _ hu)
    (polynomial_mem (A := A) (S := power N (j+1)) (fun _ hx ↦ ha (j+1) hx) s _ (hq v hw))

end Langlands.HarishChandra.Jacquet

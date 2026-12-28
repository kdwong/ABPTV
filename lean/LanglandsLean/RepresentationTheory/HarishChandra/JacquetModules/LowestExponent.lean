import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetSpectrum
import Mathlib.Algebra.Polynomial.Roots

/-! # The lowest eigenvalue on a real ray -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : End ℂ V} {U : Submodule ℂ V} {χ : ℂ}

/-- A nonzero eigenform determines a lowest ordinary eigenvalue on
its lower ray, even for a nonsemisimple operator on an infinite quotient.

Blueprint: harish_chandra.lowest_exponent
-/
theorem lowest_exponent
    (ha : ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ v, aeval A p v ∈ U)
    (f : Dual ℂ V) (hf : f ≠ 0) (hu : ∀ v ∈ U, f v = 0)
    (he : ∀ v, f (A v) = χ • f v) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ (v : V) (p : Polynomial ℂ), v ∉ U ∧
      A v - (χ - t) • v ∈ U ∧ (∀ x, aeval A p x ∈ U) ∧
      ∀ s : ℝ, 0 < s → p.eval (χ - t - s) ≠ 0 := by
  classical
  let R := {p : Polynomial ℂ | p ≠ 0 ∧ ∀ x, aeval A p x ∈ U}
  obtain ⟨p,⟨hp,hp'⟩,hm⟩ := (measure (fun p : Polynomial ℂ ↦ p.natDegree)).wf.has_min R ha
  have hχ : p.eval χ = 0 := by
    by_contra hn
    apply hf
    refine LinearMap.ext fun v ↦ ?_
    have hz := hu _ (hp' v)
    rw [polynomial_weight he] at hz
    exact (smul_eq_zero.mp hz).resolve_left hn
  let S := (p.roots.toFinset.image fun z ↦ (χ - z).re).filter fun t : ℝ ↦ 0 ≤ t ∧ p.eval (χ - t) = 0
  have hs (t : ℝ) (ht : 0 ≤ t) (hz : p.eval (χ - t) = 0) : t ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨χ-t,?_,?_⟩,ht,hz⟩
    · exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hz)
    · rw [sub_sub_cancel,Complex.ofReal_re]
  have hs₀ : S.Nonempty := ⟨0,hs 0 le_rfl (by simpa using hχ)⟩
  let t := S.max' hs₀
  obtain ⟨ht,hz⟩ := (Finset.mem_filter.mp (S.max'_mem hs₀)).2
  have hlow (s : ℝ) (hs' : 0 < s) : p.eval (χ - t - s) ≠ 0 := by
    intro e
    have he' := hs (t+s) (add_nonneg ht hs'.le) (by rw [Complex.ofReal_add,← sub_sub]; exact e)
    exact (not_le.mpr (lt_add_of_pos_right t hs')) (Finset.le_max' S _ he')
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show IsRoot p (χ - t) from hz)
  have hn : q ≠ 0 := fun e ↦ hp (by rw [hq,e,mul_zero])
  have hv : ∃ x, aeval A q x ∉ U := by
    by_contra! hx
    apply hm q ⟨hn,hx⟩
    change q.natDegree < p.natDegree
    rw [hq,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C,add_comm]
    exact Nat.lt_succ_self _
  obtain ⟨x,hx⟩ := hv
  refine ⟨t,ht,_,p,hx,?_,hp',hlow⟩
  have h₀ := hp' x
  rwa [hq,map_mul,End.mul_apply,map_sub,aeval_X,aeval_C,LinearMap.sub_apply,
    Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,End.one_apply] at h₀

end Langlands.HarishChandra.Jacquet

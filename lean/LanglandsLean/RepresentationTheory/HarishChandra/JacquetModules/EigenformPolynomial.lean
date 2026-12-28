import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetSpectrum
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetTorsion

/-! # Eigenforms at roots of a minimal annihilator -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : End ℂ V} {U : Submodule ℂ V} {χ : ℂ}

/-- If no eigenform of the quotient has exponent on a given lower
ray, its minimal polynomial does not vanish anywhere on that ray.

Blueprint: harish_chandra.eigenform_polynomial
-/
theorem polynomial_of_no_eigenform (h : ∀ v ∈ U, A v ∈ U)
    (ha : ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ v, aeval A p v ∈ U)
    (he : ∀ t : ℝ, 0 ≤ t → ∀ f : Dual ℂ V, (∀ v ∈ U, f v = 0) →
      (∀ v, f (A v) = (χ - t) • f v) → f = 0) :
    ∃ p : Polynomial ℂ, (∀ t : ℝ, 0 ≤ t → p.eval (χ - t) ≠ 0) ∧
      ∀ v, aeval A p v ∈ U := by
  let R := {p : Polynomial ℂ | p ≠ 0 ∧ ∀ x, aeval A p x ∈ U}
  obtain ⟨p,⟨hp,hp'⟩,hm⟩ := (measure (fun p : Polynomial ℂ ↦ p.natDegree)).wf.has_min R ha
  refine ⟨p,fun t ht hz ↦ ?_,hp'⟩
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show IsRoot p (χ - t) from hz)
  have hn : q ≠ 0 := fun e ↦ hp (by rw [hq,e,mul_zero])
  have hv : ∃ x, aeval A q x ∉ U := by
    by_contra! hx
    apply hm q ⟨hn,hx⟩
    change q.natDegree < p.natDegree
    rw [hq,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C,add_comm]
    exact Nat.lt_succ_self _
  obtain ⟨x,hx⟩ := hv
  obtain ⟨g,hg,hg'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hu (v : V) (hv : v ∈ U) : g v = 0 := by
    have hm' : g v ∈ U.map g := ⟨v,hv,rfl⟩
    rwa [hg',Submodule.mem_bot] at hm'
  have hf : g.comp (aeval A q) = 0 := by
    apply he t ht (g.comp (aeval A q)) (fun v hv ↦ hu (aeval A q v) (polynomial_mem h q v hv))
    intro v
    have h₀ := hu _ (hp' v)
    rw [hq,mul_comm,map_mul,End.mul_apply,map_sub,aeval_X,aeval_C,LinearMap.sub_apply,
      Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,End.one_apply,map_sub,map_sub,
      map_smul,map_smul,sub_eq_zero] at h₀
    exact h₀
  exact hg (LinearMap.congr_fun hf x)

end Langlands.HarishChandra.Jacquet

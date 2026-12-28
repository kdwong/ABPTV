import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.EigenformPolynomial
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteQuotientSpectrum

/-! # Ordinary exponents as roots of an annihilator -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : End ℂ V} {U : Submodule ℂ V}

/-- The minimal annihilator of a finite quotient has precisely the
ordinary exponents as roots.

Blueprint: harish_chandra.ordinary_polynomial
-/
theorem ordinary_polynomial [Module.Finite ℂ (V ⧸ U)] (h : ∀ v ∈ U, A v ∈ U) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ (∀ v, aeval A p v ∈ U) ∧
      ∀ z : ℂ, p.eval z = 0 ↔ ∃ f : Dual ℂ V, f ≠ 0 ∧
        (∀ v ∈ U, f v = 0) ∧ ∀ v, f (A v) = z • f v := by
  let R := {p : Polynomial ℂ | p ≠ 0 ∧ ∀ x, aeval A p x ∈ U}
  obtain ⟨p,⟨hp,hp'⟩,hm⟩ := (measure (fun p : Polynomial ℂ ↦ p.natDegree)).wf.has_min R
    (quotient_polynomial h)
  refine ⟨p,hp,hp',fun z ↦ ⟨fun hz ↦ ?_,?_⟩⟩
  · obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show IsRoot p z from hz)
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
    refine ⟨g.comp (aeval A q),fun e ↦ hg (LinearMap.congr_fun e x),
      fun v hv ↦ hu _ (polynomial_mem h q v hv),fun v ↦ ?_⟩
    have h₀ := hu _ (hp' v)
    rw [hq,mul_comm,map_mul,End.mul_apply,map_sub,aeval_X,aeval_C,LinearMap.sub_apply,
      Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,End.one_apply,map_sub,map_sub,
      map_smul,map_smul,sub_eq_zero] at h₀
    exact h₀
  rintro ⟨f,hf,hu,he⟩
  by_contra hn
  apply hf
  refine LinearMap.ext fun v ↦ ?_
  have hh := hu _ (hp' v)
  rw [polynomial_weight he] at hh
  exact (smul_eq_zero.mp hh).resolve_left hn

end Langlands.HarishChandra.Jacquet

import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPolynomial

/-! # The locally finite part of a grading -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (A : End ℂ V)

/-- The vectors contained in a finite-dimensional cyclic subspace.

Blueprint: harish_chandra.finite_grading
-/
def finiteFor : Submodule ℂ V where
  carrier := {v | ∃ p : Polynomial ℂ, p ≠ 0 ∧ aeval A p v = 0}
  zero_mem' := ⟨1,one_ne_zero,map_zero _⟩
  add_mem' := by
    rintro v w ⟨p,hp,hv⟩ ⟨q,hq,hw⟩
    refine ⟨p*q,mul_ne_zero hp hq,?_⟩
    rw [map_add]
    have hw' : aeval A (p*q) w = 0 := by rw [map_mul,End.mul_apply,hw,map_zero]
    rw [hw',add_zero,mul_comm,map_mul,End.mul_apply,hv,map_zero]
  smul_mem' := by
    rintro c v ⟨p,hp,hv⟩
    exact ⟨p,hp,by rw [map_smul,hv,smul_zero]⟩

/-- Restriction to the locally finite part.

Blueprint: harish_chandra.finite_grading
-/
def finiteGrading : End ℂ (finiteFor A) :=
  A.restrict (p := finiteFor A) fun v hv ↦ by
    obtain ⟨p,hp,hv⟩ := hv
    refine ⟨p,hp,?_⟩
    rw [← polynomial_intertwine (A := A) (B := A) (T := A) (fun _ ↦ rfl),hv,map_zero]

/-- A vector in the locally finite part still satisfies its
annihilating polynomial for the restricted operator.

Blueprint: harish_chandra.finite_grading
-/
theorem polynomial_finiteGrading (v : finiteFor A) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ aeval (finiteGrading A) p v = 0 := by
  obtain ⟨p,hp,hv⟩ := v.property
  refine ⟨p,hp,Subtype.ext ?_⟩
  exact (polynomial_intertwine (A := finiteGrading A) (B := A) (T := (finiteFor A).subtype)
    (fun _ ↦ rfl) p v).trans hv

/-- Every eigenvector belongs to the locally finite part.

Blueprint: harish_chandra.finite_grading
-/
theorem eigenvector_finiteFor {χ : ℂ} {v : V} (hv : A v = χ • v) : v ∈ finiteFor A := by
  refine ⟨X - C χ,X_sub_C_ne_zero χ,?_⟩
  rw [map_sub,aeval_X,aeval_C,LinearMap.sub_apply,Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply,End.one_apply,hv,sub_self]

/-- For a locally finite operator each eigenform exponent occurs
on an eigenvector. The multiplicity need not be finite.

Blueprint: harish_chandra.finite_grading
-/
theorem eigenvector_of_eigenform {χ : ℂ}
    (ha : ∀ v, ∃ p : Polynomial ℂ, p ≠ 0 ∧ aeval A p v = 0)
    (f : Dual ℂ V) (hf : f ≠ 0) (he : ∀ v, f (A v) = χ • f v) :
    ∃ v, v ≠ 0 ∧ A v = χ • v := by
  obtain ⟨v,hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! hn
    exact hf (LinearMap.ext hn)
  let S := {p : Polynomial ℂ | p ≠ 0 ∧ aeval A p v = 0}
  obtain ⟨p,⟨hp,hp'⟩,hm⟩ := (measure (fun p : Polynomial ℂ ↦ p.natDegree)).wf.has_min S (ha v)
  have hχ := congrArg f hp'
  rw [polynomial_weight he,map_zero] at hχ
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr
    (show IsRoot p χ from (smul_eq_zero.mp hχ).resolve_right hv)
  have hn : q ≠ 0 := fun e ↦ hp (by rw [hq,e,mul_zero])
  refine ⟨aeval A q v,fun hz ↦ hm q ⟨hn,hz⟩ ?_,?_⟩
  · change q.natDegree < p.natDegree
    rw [hq,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C,add_comm]
    exact Nat.lt_succ_self _
  rwa [hq,map_mul,End.mul_apply,map_sub,aeval_X,aeval_C,LinearMap.sub_apply,
    Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,End.one_apply,sub_eq_zero] at hp'

end Langlands.HarishChandra.Jacquet

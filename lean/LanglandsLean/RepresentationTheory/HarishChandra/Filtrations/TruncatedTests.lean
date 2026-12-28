import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetTests
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetTorsion
import Mathlib.Algebra.Polynomial.BigOperators

/-! # Uniform annihilators at each finite order of the nilradical filtration -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {D : Type*} [AddCommGroup D] [Module ℂ D] {U W : Submodule ℂ D}
  {A : End ℂ D} {χ : ℂ} (hU : ∀ v ∈ U, A v ∈ U)

/-- Individual polynomial tests give a common test modulo a subspace
of finite codimension. The subspace itself need not be stable.

Blueprint: harish_chandra.truncated_tests
-/
theorem test_polynomial [Module.Finite ℂ (D ⧸ W)] (h : W.dualAnnihilator ≤ testSpace χ hU) :
    ∃ p : Polynomial ℂ, (∀ t : ℝ, 0 ≤ t → p.eval (χ - t) ≠ 0) ∧
      ∀ v ∈ U, aeval A p v ∈ W := by
  classical
  have hf : Module.Finite ℂ W.dualAnnihilator :=
    Submodule.finite_dualAnnihilator_iff.mpr inferInstance
  obtain ⟨S,hS⟩ := Module.finite_def.mp hf
  have he (f : W.dualAnnihilator) : ∃ p : Polynomial ℂ,
      (∀ t : ℝ, 0 ≤ t → p.eval (χ - t) ≠ 0) ∧ ∀ v ∈ U, f.val (aeval A p v) = 0 :=
    h f.property
  choose p hp hk using he
  let b := ∏ f ∈ S, p f
  refine ⟨b,fun t ht ↦ ?_,fun v hv ↦ ?_⟩
  · unfold b
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hp i t ht
  have hz (f : W.dualAnnihilator) : f.val (aeval A b v) = 0 := by
    have hm : f ∈ Submodule.span ℂ (S : Set W.dualAnnihilator) := hS.symm ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem f hmem =>
      obtain ⟨q,hq⟩ : p f ∣ b := Finset.dvd_prod_of_mem p hmem
      rw [hq,map_mul,End.mul_apply]
      exact hk f _ (polynomial_mem hU q v hv)
    | zero => rfl
    | add f g _ _ hf hg =>
      change f.val _ + g.val _ = 0
      rw [hf,hg,zero_add]
    | smul c f _ hf =>
      change c • f.val _ = (0 : ℂ)
      rw [hf,smul_zero]
  by_contra hn
  obtain ⟨f,hf,hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  apply hf
  refine hz ⟨f,(W.mem_dualAnnihilator _).mpr fun v hv ↦ ?_⟩
  have hw : f v ∈ W.map f := ⟨_,hv,rfl⟩
  rwa [hf',Submodule.mem_bot] at hw

/-- The normalization may be fixed separately at each truncation.

Blueprint: harish_chandra.truncated_tests
-/
theorem truncated_polynomials {N : Set (End ℂ D)}
    (hf : ∀ j, Module.Finite ℂ (D ⧸ power N j)) (h : torsion N ≤ testSpace χ hU) :
    ∃ b : ℕ → Polynomial ℂ, (∀ j, (b j).eval χ = 1) ∧
      ∀ j v, v ∈ U → aeval A (b j) v ∈ power N j := by
  have hh (j : ℕ) : (power N j).dualAnnihilator ≤ testSpace χ hU :=
    fun f hm ↦ h (show f ∈ torsion N from ⟨j,((power N j).mem_dualAnnihilator _).mp hm⟩)
  choose p hp hk using fun j ↦ @test_polynomial _ _ _ _ _ _ _ hU (hf j) (hh j)
  refine ⟨fun j ↦ C (((p j).eval χ)⁻¹) * p j,fun j ↦ ?_,fun j v hv ↦ ?_⟩
  · have hj : (p j).eval χ ≠ 0 := by simpa only [Complex.ofReal_zero,sub_zero] using hp j 0 le_rfl
    rw [eval_mul, eval_C, inv_mul_cancel₀ hj]
  rw [map_mul, aeval_C, End.mul_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, End.one_apply]
  exact Submodule.smul_mem _ _ (hk j v hv)

end Langlands.HarishChandra.Jacquet

import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Complex.Basic

/-!
# A Cartan element for a prescribed simple-root base

Home node: root_data.positive_cartan_element_of_base.
The base and its height are Mathlib's existing root-pairing objects.
Extending the value one on its independent simple roots and using
finite-dimensional biduality constructs the original evaluating vector.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Module
open scoped BigOperators

namespace Langlands.RootData

/-- A prescribed simple-root base has a regular Cartan element with exact
integer height evaluations, including when the roots have a common kernel.

Blueprint: root_data.positive_cartan_element_of_base
-/
theorem exists_cartan_element_root_eq_height
    {J A N : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup N] [Module ℂ N]
    (P : RootPairing J ℂ (Dual ℂ A) N) (b : P.Base) :
    ∃ H₀ : A, (∀ i ∈ b.support, P.root i H₀ = 1) ∧
      (∀ i, P.root i H₀ = (b.height i : ℂ)) ∧
      (∀ i, (P.root i H₀).im = 0 ∧ P.root i H₀ ≠ 0) ∧
      ∀ i, b.IsPos i ↔ 0 < (P.root i H₀).re := by
  classical
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_eq_one b.linearIndepOn_root
  let H₀ := (Module.evalEquiv ℂ A).symm f
  have hsimple (i : J) (hi : i ∈ b.support) : P.root i H₀ = 1 := by
    rw [Module.apply_evalEquiv_symm_apply]
    exact hf i hi
  have hheight (i : J) : P.root i H₀ = (b.height i : ℂ) := by
    obtain ⟨v, _, _, hv⟩ := b.exists_root_eq_sum_int i
    rw [b.height_eq_sum hv]
    calc
      P.root i H₀ = (∑ j ∈ b.support, v j • P.root j) H₀ :=
        congrArg (fun ψ : Dual ℂ A ↦ ψ H₀) hv
      _ = ∑ j ∈ b.support, (v j : ℂ) := by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hsimple j hj]
        simp only [zsmul_eq_mul, mul_one]
      _ = ((∑ j ∈ b.support, v j : ℤ) : ℂ) := by simp only [Int.cast_sum]
  refine ⟨H₀, hsimple, hheight, ?_, ?_⟩
  · intro i
    rw [hheight]
    exact ⟨by simp, Int.cast_ne_zero.mpr (b.height_ne_zero i)⟩
  · intro i
    rw [hheight, Complex.intCast_re]
    exact_mod_cast (b.isPos_iff (i := i))

end Langlands.RootData

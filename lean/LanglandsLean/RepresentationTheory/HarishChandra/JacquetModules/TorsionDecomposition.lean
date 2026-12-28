import LanglandsLean.RepresentationTheory.HarishChandra.Jets.FiniteTorsion
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Generalized eigenvectors in the full-dual Jacquet module -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {N : Set (End ℂ V)} [Module.Finite ℂ (Submodule.span ℂ N)] [Module.Finite ℂ (V ⧸ power N 1)]

/-- Stability and finite dimensionality in each order imply local
finiteness of the grading and give the generalized weight expansion.

Blueprint: harish_chandra.torsion_decomposition
-/
theorem torsion_decomposition (A : End ℂ V)
    (hA : ∀ Y ∈ N, A * Y - Y * A ∈ Submodule.span ℂ N) :
    torsion N ≤ Submodule.span ℂ {f : Dual ℂ V | f ≠ 0 ∧ f ∈ torsion N ∧
      ∃ (μ : ℂ) (m : ℕ), ((-A.dualMap - μ • (1 : End ℂ (Dual ℂ V))) ^ m) f = 0} := by
  intro f hf
  obtain ⟨k,hk⟩ := mem_torsion.mp hf
  let U := (power N k).dualAnnihilator
  have hs (g) (hg : g ∈ U) : (-A.dualMap) g ∈ U := by
    refine ((power N k).mem_dualAnnihilator _).mpr fun v hv ↦ ?_
    change -g (A v) = 0
    rw [((power N k).mem_dualAnnihilator _).mp hg _ (stable A hA k hv),neg_zero]
  let B : End ℂ U := (-A.dualMap).restrict hs
  have : Module.Finite ℂ U := finite_torsion N k
  let S := {g : Dual ℂ V | g ≠ 0 ∧ g ∈ torsion N ∧
      ∃ (μ : ℂ) (m : ℕ), ((-A.dualMap - μ • (1 : End ℂ (Dual ℂ V))) ^ m) g = 0}
  have h : (⊤ : Submodule ℂ U) ≤ (Submodule.span ℂ S).comap U.subtype := by
    rw [← B.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun μ g hg ↦ ?_
    change g.val ∈ Submodule.span ℂ S
    by_cases hz : g.val = 0
    · exact hz.symm ▸ Submodule.zero_mem _
    obtain ⟨m,hm⟩ := (B.mem_maxGenEigenspace μ g).mp hg
    refine Submodule.subset_span ⟨hz,⟨k,((power N k).mem_dualAnnihilator _).mp g.property⟩,μ,m,?_⟩
    have he (n : ℕ) : ((-A.dualMap - μ • (1 : End ℂ (Dual ℂ V))) ^ n) g.val =
        (((B - μ • (1 : End ℂ U)) ^ n) g).val := by
      induction n with
      | zero => rw [pow_zero,pow_zero,End.one_apply,End.one_apply]
      | succ i hi =>
        rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,hi]
        rfl
    rw [he,hm]
    rfl
  exact h (show (⟨f,((power N k).mem_dualAnnihilator _).mpr hk⟩ : U) ∈
    (⊤ : Submodule ℂ U) from Submodule.mem_top)

end Langlands.HarishChandra.Jacquet

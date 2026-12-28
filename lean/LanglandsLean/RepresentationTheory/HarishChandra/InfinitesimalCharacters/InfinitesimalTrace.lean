import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.ScalarConjugation
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneCompact

/-! # Infinitesimal covariance of a matrix over the Lie algebra -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Taking traces of a commutation identity in a noncommutative
coefficient algebra cancels the terms with complex matrix entries.

Blueprint: harish_chandra.infinitesimal_trace
-/
theorem trace_commute {R : Type*} [Ring R] [Algebra ℂ R]
    (M : Matrix ι ι R) (a : R) (U : Matrix ι ι ℂ)
    (h : Commute (Matrix.diagonal (fun _ ↦ a) + U.map (algebraMap ℂ R)) M) (n : ℕ) :
    (M ^ n).trace * a = a * (M ^ n).trace := by
  have he := congrArg Matrix.trace (h.pow_right n).eq
  rw [add_mul,mul_add,Matrix.trace_add,Matrix.trace_add,trace_scalar_cycle,
    add_left_inj] at he
  simpa only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Finset.sum_mul,Finset.mul_sum] using he.symm

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]

/-- Entrywise infinitesimal covariance of the matrix gives centrality
of the powers of its image after taking the trace.

Blueprint: harish_chandra.infinitesimal_trace
-/
theorem lie_trace (A : Matrix ι ι g) (σ : g →ₗ⁅ℂ⁆ End ℂ V)
    (ha : ∀ X : g, ∃ U : Matrix ι ι ℂ, ∀ j k,
      ⁅X,A j k⁆ = ∑ l, (U l k • A j l - U j l • A l k))
    (n : ℕ) (X : g) : (A.map σ ^ n).trace * σ X = σ X * (A.map σ ^ n).trace := by
  obtain ⟨U,hU⟩ := ha X
  refine trace_commute _ _ U ?_ n
  change (_ + _) * _ = _ * (_ + _)
  rw [add_mul,mul_add]
  ext j k : 1
  rw [Matrix.add_apply,Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  have he := congrArg σ (hU j k)
  rw [σ.map_lie,LieRing.of_associative_ring_bracket,map_sum] at he
  simp only [map_sub,map_smul,Algebra.smul_def,Finset.sum_sub_distrib] at he
  rw [Matrix.map_apply,Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.map_apply]
  have hh : (∑ l, σ (A j l) * algebraMap ℂ (End ℂ V) (U l k)) =
      ∑ l, algebraMap ℂ (End ℂ V) (U l k) * σ (A j l) :=
    Finset.sum_congr rfl fun l _ ↦ (Algebra.commutes _ _).symm
  rw [hh]
  exact (sub_eq_sub_iff_add_eq_add.mp he).trans (add_comm _ _)

end Langlands.HarishChandra.Osborne

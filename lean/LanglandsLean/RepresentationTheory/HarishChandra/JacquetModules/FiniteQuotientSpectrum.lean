import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPolynomial
import Mathlib.LinearAlgebra.Charpoly.Basic

/-! # Ordinary exponents on finite dimensional quotients -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {U : Submodule ℂ V}
  [Module.Finite ℂ (V ⧸ U)] {A : End ℂ V}

/-- A finite quotient gives a common annihilator.

Blueprint: harish_chandra.finite_quotient_spectrum
-/
theorem quotient_polynomial (hs : ∀ v ∈ U, A v ∈ U) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ v, aeval A p v ∈ U := by
  let B : End ℂ (V ⧸ U) := U.mapQ U A (fun _ hv ↦ hs _ hv)
  have he (v) : U.mkQ (A v) = B (U.mkQ v) := rfl
  refine ⟨B.charpoly,B.charpoly_monic.ne_zero,fun v ↦ ?_⟩
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change U.mkQ (aeval A B.charpoly v) = 0
  rw [polynomial_intertwine he, B.aeval_self_charpoly, LinearMap.zero_apply]

/-- The ordinary weights of any endomorphism on a finite quotient form a finite set.

Blueprint: harish_chandra.finite_quotient_spectrum
-/
theorem finite_ordinary_weights (hs : ∀ v ∈ U, A v ∈ U) :
    {μ : ℂ | ∃ f : Dual ℂ V, f ≠ 0 ∧ (∀ v ∈ U, f v = 0) ∧
        ∀ v, f (A v) = μ • f v}.Finite := by
  obtain ⟨p,hp,h⟩ := quotient_polynomial hs
  refine p.roots.toFinset.finite_toSet.subset ?_
  rintro μ ⟨f,hf,h₀,he⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset,mem_roots hp]
  by_contra hn
  apply hf
  refine LinearMap.ext fun v ↦ ?_
  have hh := h₀ _ (h v)
  rw [polynomial_weight he] at hh
  exact (smul_eq_zero.mp hh).resolve_left hn

end Langlands.HarishChandra.Jacquet

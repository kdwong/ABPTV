import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEstimate
import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.FiniteHom

/-! # Algebraicity on Levi coinvariants -/

noncomputable section

open Langlands.RealCoveringGroups Module Polynomial

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V W l H : Type*} [Group H] [LieRing l] [LieAlgebra ℂ l]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : HarishChandraPair H l} {τ : Representation ℂ H W} {d : l →ₗ⁅ℂ⁆ End ℂ W}
  {N : Set (End ℂ V)} {A : End ℂ V}

/-- Transfer an annihilator across the quotient projection.

Blueprint: harish_chandra.jacquet_levi
-/
theorem coinvariant_polynomial (h : IsHarishChandraModule Q τ d)
    (q : V →ₗ[ℂ] W) (hq : LinearMap.ker q = power N 1)
    (B : Hom τ d τ d) (he : ∀ v, q (A v) = B (q v)) :
    ∃ b : Polynomial ℂ, b ≠ 0 ∧ ∀ v, aeval A b v ∈ power N 1 := by
  obtain ⟨b,hb,hB⟩ := endomorphism_polynomial h B
  refine ⟨b,hb,fun v ↦ ?_⟩
  rw [← hq, LinearMap.mem_ker, polynomial_intertwine (T := q) (B := B.toLinearMap) he,
    hB, LinearMap.zero_apply]

/-- The ordinary coinvariants being Harish-Chandra suffices for the
common polynomial in the eigenvector criterion.

Blueprint: harish_chandra.jacquet_levi
-/
theorem levi_polynomial {τ : Representation ℂ H (V ⧸ power N 1)}
    {d : l →ₗ⁅ℂ⁆ End ℂ (V ⧸ power N 1)}
    (h : IsHarishChandraModule Q τ d) {a : l}
    (hf : ∀ k, Q.adjoint k a = a) (hc : ∀ Z : l, ⁅a,Z⁆ = 0)
    (he : ∀ v, (power N 1).mkQ (A v) = d a ((power N 1).mkQ v)) (U : Submodule ℂ V) :
    ∃ b : Polynomial ℂ, b ≠ 0 ∧ ∀ v ∈ U, aeval A b v ∈ power N 1 := by
  obtain ⟨b,hb,hd⟩ := central_polynomial h hf hc
  refine ⟨b,hb,fun v _ ↦ ?_⟩
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (power N 1).mkQ (aeval A b v) = 0
  rw [polynomial_intertwine he, hd, LinearMap.zero_apply]

end Langlands.HarishChandra.Jacquet

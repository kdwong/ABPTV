import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClosedIntertwinerInvariantNorm
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic

/-!
# An actual ambient eigenvector from a finite-dimensional operator algebra

The trace and characteristic polynomial are taken only on the existing
finite-dimensional operator subalgebra. A resulting nonzero eigenoperator
is evaluated on the original ambient space, which may be infinite
dimensional. This supplies the original composed-intertwiner eigenvalue
used by the closed-range and norm-preserving unitarity theorems.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- Nonzero trace of left multiplication in the actual finite operator
subalgebra gives a nonzero eigenvalue on the original ambient carrier.
The ambient carrier is not required to be finite dimensional.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_nonzero_eigenvalue_of_operator_algebra_mul_trace_ne_zero
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (B : Subalgebra ℂ (Module.End ℂ U)) [Module.Finite ℂ B] (A : B)
    (htrace : LinearMap.trace ℂ B (LinearMap.mul ℂ B A) ≠ 0) :
    ∃ λ : ℂ, λ ≠ 0 ∧ Module.End.HasEigenvalue (A : Module.End ℂ U) λ := by
  classical
  let L : Module.End ℂ B := LinearMap.mul ℂ B A
  have htraceFormula : LinearMap.trace ℂ B L = L.charpoly.roots.sum :=
    Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits L.charpoly)
  have hsum : L.charpoly.roots.sum ≠ 0 := by
    rw [← htraceFormula]
    exact htrace
  have hsumzero (s : Multiset ℂ) (hs : ∀ z ∈ s, z = 0) : s.sum = 0 := by
    induction s using Multiset.induction_on with
    | empty => rfl
    | cons z s ih =>
      rw [Multiset.sum_cons, hs z (by simp), ih (fun w hw ↦ hs w (by simp [hw]))]
      exact zero_add 0
  obtain ⟨λ, hλroot, hλ⟩ : ∃ λ ∈ L.charpoly.roots, λ ≠ 0 := by
    by_contra! h
    exact hsum (hsumzero L.charpoly.roots h)
  have hλpoly : L.charpoly.IsRoot λ :=
    (Polynomial.mem_roots L.charpoly_monic.ne_zero).mp hλroot
  have hλL : L.HasEigenvalue λ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly L λ).mpr hλpoly
  obtain ⟨T, hT⟩ := hλL.exists_hasEigenvector
  have hTop : (T : Module.End ℂ U) ≠ 0 := by
    intro hz
    exact hT.2 (Subtype.ext hz)
  obtain ⟨u, hu⟩ : ∃ u : U, (T : Module.End ℂ U) u ≠ 0 := by
    by_contra! h
    apply hTop
    ext u
    exact h u
  have hAT : A * T = λ • T := Module.End.mem_eigenspace_iff.mp hT.1
  have hactual : (A : Module.End ℂ U) ((T : Module.End ℂ U) u) =
      λ • (T : Module.End ℂ U) u := by
    exact congrArg (fun b : B ↦ (b : Module.End ℂ U) u) hAT
  refine ⟨λ, hλ, Module.End.hasEigenvalue_of_hasEigenvector ?_⟩
  exact ⟨Module.End.mem_eigenspace_iff.mpr hactual, hu⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original finite operator algebra and its nonzero multiplication
trace supply the actual eigenvalue and hence an invariant form equivalent
to the original source norm. The finite-index application must construct
this algebra and derive its trace hypothesis from the original summand.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_invariant_hermitianForm_with_norm_bounds_of_finite_operator_trace
    {G V U : Type*} [Group G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    (π : ContRepresentation ℂ G V) (σ : ContRepresentation ℂ G U)
    (hσ : ∀ (g : G) (u z : U), inner ℂ (σ g u) (σ g z) = inner ℂ u z)
    (hirr : ∀ S : Submodule ℂ V, IsClosed (S : Set V) →
      (∀ (g : G) (v : V), v ∈ S → π g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (F : V →L[ℂ] U) (L : U →L[ℂ] V)
    (hF : ∀ (g : G) (v : V), F (π g v) = σ g (F v))
    (hL : ∀ (g : G) (u : U), L (σ g u) = π g (L u))
    (B : Subalgebra ℂ (Module.End ℂ U)) [Module.Finite ℂ B]
    (hA : (F.comp L).toLinearMap ∈ B)
    (htrace : LinearMap.trace ℂ B
      (LinearMap.mul ℂ B ⟨(F.comp L).toLinearMap, hA⟩) ≠ 0) :
    ∃ (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (a C : ℝ),
      b.IsSymm ∧
      (∀ (g : G) (v w : V), b (π g v) (π g w) = b v w) ∧
      0 < a ∧ 0 < C ∧
      (∀ v : V, a * ‖v‖ ^ 2 ≤ (b v v).re) ∧
      ∀ v : V, (b v v).re ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨λ, hλ, hEigen⟩ :=
    exists_nonzero_eigenvalue_of_operator_algebra_mul_trace_ne_zero
      B ⟨(F.comp L).toLinearMap, hA⟩ htrace
  exact exists_invariant_hermitianForm_with_norm_bounds_of_composite_eigenvalue
    π σ hσ hirr F L hF hL λ hλ hEigen

end Langlands.RealCoveringGroups

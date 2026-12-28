import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The commutant after a finite rank projection -/

noncomputable section

open Representation

namespace Langlands.HarishChandra

variable {D V U : Type*} [Monoid D] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]

/-- The compressed operators on a finite dimensional subspace of a
simple representation have scalar commutant.

Blueprint: harish_chandra.compressed_schur
-/
theorem compressed_schur (π : Representation ℂ D V) [π.IsIrreducible]
    (j : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] U) (hp : ∀ u, p (j u) = u)
    (T : Module.End ℂ U) (ht : ∀ d u, T (p (π d (j u))) = p (π d (j (T u)))) :
    ∃ a : ℂ, ∀ u, T u = a • u := by
  rcases subsingleton_or_nontrivial U with h | h
  · exact ⟨0, fun _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨a, ha⟩ := T.exists_eigenvalue
  obtain ⟨x, hx⟩ := ha.exists_hasEigenvector
  let S : Subrepresentation π := {
    toSubmodule := {
      carrier := {v | ∀ d, T (p (π d v)) = a • p (π d v)}
      add_mem' := fun {v w} hv hw d ↦ by simp only [map_add, hv d, hw d, smul_add]
      zero_mem' := fun d ↦ by simp
      smul_mem' := fun b v hv d ↦ by simp only [map_smul, hv d, smul_comm b a] }
    apply_mem_toSubmodule := fun e v hv d ↦ by
      simpa only [map_mul, Module.End.mul_apply] using hv (d * e) }
  have hm : j x ∈ S := fun d ↦ by rw [ht, hx.apply_eq_smul, map_smul, map_smul, map_smul]
  rcases eq_bot_or_eq_top S with he | he
  · rw [he] at hm
    exact False.elim (hx.2 (by rw [← hp x, show j x = 0 from hm, map_zero]))
  refine ⟨a, fun u ↦ ?_⟩
  have h : j u ∈ S := he.symm ▸ Submodule.mem_top
  simpa only [map_one, Module.End.one_apply, hp] using h 1

end Langlands.HarishChandra

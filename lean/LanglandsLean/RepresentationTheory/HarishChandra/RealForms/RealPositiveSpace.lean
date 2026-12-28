import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ThreeSigns

/-! # Conjugation of a positive spectral subspace -/

noncomputable section

open Module
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Parabolic

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Conjugation commuting with a grading preserves the positive summand.

Blueprint: harish_chandra.real_positive_space
-/
theorem real_positive_space (D : End ℂ V) (N M : Set V) (Z : Submodule ℂ V)
    (ht : Submodule.span ℂ N ⊔ Submodule.span ℂ M ⊔ Z = ⊤)
    (hn : ∀ X ∈ N, ∃ z : ℂ, 0 < z.re ∧ D X = z • X)
    (hm : ∀ X ∈ M, ∃ z : ℂ, z.re < 0 ∧ D X = z • X)
    (hz : ∀ X ∈ Z, D X = 0)
    (σ : V →ₗ⋆[ℂ] V) (hc : ∀ X, σ (D X) = D (σ X)) :
    Submodule.span ℂ N ≤ (Submodule.span ℂ N).comap σ := by
  have h (A : Set V) (S : Set ℂ) (ha : ∀ X ∈ A, ∃ z ∈ S, D X = z • X) :
      Submodule.span ℂ A ≤ ⨆ z ∈ S, D.eigenspace z := by
    refine Submodule.span_le.mpr fun X hx ↦ ?_
    obtain ⟨z,hz,h⟩ := ha X hx
    exact Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz (End.mem_eigenspace_iff.mpr h))
  have he := (three_signs D _ _ _ ht (h _ _ hn) (h _ _ hm) (fun X hx ↦
    End.mem_eigenspace_iff.mpr ((hz X hx).trans (zero_smul ℂ X).symm))).1
  refine Submodule.span_le.mpr fun X hx ↦ ?_
  obtain ⟨z,hz,hX⟩ := hn X hx
  change σ X ∈ Submodule.span ℂ N
  rw [he]
  refine Submodule.mem_iSup_of_mem (conj z) (Submodule.mem_iSup_of_mem
    (show conj z ∈ {z : ℂ | 0 < z.re} from hz) ?_)
  exact End.mem_eigenspace_iff.mpr (by rw [← hc,hX,map_smulₛₗ])

end Langlands.HarishChandra.Parabolic

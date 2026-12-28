import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # A simultaneous eigenbasis for commuting semisimple endomorphisms -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Osborne

/-- No finiteness assumption on the indexing family is necessary.

Blueprint: harish_chandra.joint_diagonal
-/
theorem joint_diagonal {ι V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (f : ι → End ℂ V) (hc : ∀ i j, Commute (f i) (f j))
    (h : ∀ i, (f i).IsSemisimple) :
    ∃ (S : Set V) (e : Basis S ℂ V), ∀ i j, ∃ c : ℂ, f i (e j) = c • e j := by
  let T := {v : V | ∀ i, ∃ c : ℂ, f i v = c • v}
  have ht : Submodule.span ℂ T = ⊤ := by
    apply top_unique
    rw [← End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      f (fun i j _ ↦ hc i j) (fun i ↦ (f i).iSup_maxGenEigenspace_eq_top)]
    refine iSup_le fun χ v hv ↦ Submodule.subset_span (show v ∈ T from fun i ↦ ?_)
    have hm := (iInf_le (fun j ↦ (f j).maxGenEigenspace (χ j)) i) hv
    rw [(h i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at hm
    exact ⟨χ i, End.mem_eigenspace_iff.mp hm⟩
  obtain ⟨S,hS,hs,hi⟩ := exists_linearIndependent ℂ T
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : S → V)) := by
    rw [Subtype.range_coe,hs,ht]
  refine ⟨S,Basis.mk hi hsp,fun i j ↦ ?_⟩
  rw [Basis.mk_apply]
  exact hS j.property i

end Langlands.HarishChandra.Osborne

import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ThreeSigns

/-! # Opposite eigenspaces for anticommuting operators -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Parabolic

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An invertible operator anticommuting with the grading exchanges the
positive and negative spectral subspaces.

Blueprint: harish_chandra.spectral_exchange
-/
theorem spectral_exchange (D a : End ℂ V) (ha : Function.Bijective a)
    (he : ∀ v, a (D v) = -D (a v)) {N M : Set V}
    (hu : Submodule.span ℂ N = ⨆ z ∈ {z : ℂ | 0 < z.re}, D.eigenspace z)
    (hw : Submodule.span ℂ M = ⨆ z ∈ {z : ℂ | z.re < 0}, D.eigenspace z) :
    Submodule.span ℂ (a '' N) = Submodule.span ℂ M := by
  rw [← Submodule.map_span,hu,hw]
  apply le_antisymm
  · refine Submodule.map_le_iff_le_comap.mpr (iSup₂_le fun z hp v hv ↦ ?_)
    change a v ∈ ⨆ z ∈ {z : ℂ | z.re < 0}, D.eigenspace z
    apply Submodule.mem_iSup_of_mem (-z)
    apply Submodule.mem_iSup_of_mem (show -z ∈ {z : ℂ | z.re < 0} from neg_lt_zero.mpr (show 0 < z.re from hp))
    have h := he v
    rw [End.mem_eigenspace_iff.mp hv,map_smul] at h
    rw [End.mem_eigenspace_iff,neg_smul,h,neg_neg]
  · refine iSup₂_le fun z hn v hv ↦ ?_
    obtain ⟨u,rfl⟩ := ha.2 v
    refine ⟨u,Submodule.mem_iSup_of_mem (-z) (Submodule.mem_iSup_of_mem
      (show -z ∈ {z : ℂ | 0 < z.re} from neg_pos.mpr (show z.re < 0 from hn)) ?_),rfl⟩
    rw [End.mem_eigenspace_iff]
    apply ha.1
    rw [he,End.mem_eigenspace_iff.mp hv,map_smul,neg_smul]

end Langlands.HarishChandra.Parabolic

import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ThreeSigns

/-! # Selecting one eigenspace in a spanning family -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Parabolic

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 900000 in
/-- A spanning family of eigenvectors spans each eigenspace separately.

Blueprint: harish_chandra.select_eigenspace
-/
theorem select_eigenspace (D : End ℂ V) (P : V → ℂ → Prop)
    (ht : ⊤ ≤ Submodule.span ℂ {v : V | ∃ z : ℂ, P v z ∧ D v = z • v})
    (c : ℂ) (U : Submodule ℂ V) (h : ∀ v, P v c → D v = c • v → v ∈ U) :
    D.eigenspace c ≤ U := by
  let S := ({c} : Set ℂ)
  let W := U ⊓ D.eigenspace c
  let Z := ⨆ z ∈ Sᶜ, D.eigenspace z
  have hw : ⊤ ≤ W ⊔ Z := by
    refine ht.trans (Submodule.span_le.mpr ?_)
    rintro v ⟨z,hp,hv⟩
    by_cases hz : z = c
    · subst z
      exact Submodule.mem_sup_left (show v ∈ W from ⟨h v hp hv,End.mem_eigenspace_iff.mpr hv⟩)
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem z
      (Submodule.mem_iSup_of_mem (show z ∈ Sᶜ from hz) (End.mem_eigenspace_iff.mpr hv)))
  have hd : Disjoint (D.eigenspace c) Z :=
    (D.eigenspaces_iSupIndep.disjoint_biSup_biSup (show Disjoint S Sᶜ from disjoint_compl_right)).mono_left
      (le_iSup₂_of_le c (show c ∈ S from rfl) le_rfl)
  intro v hv
  obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp (hw (show v ∈ ⊤ from Submodule.mem_top))
  have he := Submodule.disjoint_def.mp hd z ((Submodule.add_mem_iff_right _ hw.2).mp hv) hz
  rw [he,add_zero]
  exact hw.1

end Langlands.HarishChandra.Parabolic

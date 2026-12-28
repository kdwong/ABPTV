import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ThreeSigns

/-! # Determination of one spectral summand from a minimal Iwasawa sum -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Parabolic

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 1300000 in
/-- The negative spectral space is already determined by one sum.

Blueprint: harish_chandra.one_sided_spectrum
-/
theorem one_sided_spectrum (D θ : End ℂ V) (W A K : Submodule ℂ V)
    (hθ : ∀ v, θ (D v) = -D (θ v))
    (hw : W ≤ ⨆ z ∈ {z : ℂ | z.re < 0}, D.eigenspace z)
    (ha : ∀ a ∈ A, D a = 0) (hk : ∀ k ∈ K, θ k = k) (ht : W ⊔ A ⊔ K = ⊤) :
    W = ⨆ z ∈ {z : ℂ | z.re < 0}, D.eigenspace z := by
  let S := {z : ℂ | z.re < 0}
  let E := ⨆ z ∈ S, D.eigenspace z
  let F := ⨆ z ∈ Sᶜ, D.eigenspace z
  have he : E ≤ F.comap θ := by
    refine iSup₂_le fun c hc v hv ↦ ?_
    have h : -c ∈ Sᶜ := not_lt.mpr (neg_nonneg.mpr (le_of_lt (show c.re < 0 from hc)))
    change θ v ∈ F
    refine Submodule.mem_iSup_of_mem (-c) (Submodule.mem_iSup_of_mem h ?_)
    have hu := congrArg θ (End.mem_eigenspace_iff.mp hv)
    rw [hθ,map_smul,neg_eq_iff_eq_neg,← neg_smul] at hu
    exact End.mem_eigenspace_iff.mpr hu
  have hz (v : V) (h : D v = 0) : v ∈ F :=
    Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (show 0 ∈ Sᶜ by simp [S])
      (End.mem_eigenspace_iff.mpr (h.trans (zero_smul ℂ v).symm)))
  have hd : Disjoint E F := D.eigenspaces_iSupIndep.disjoint_biSup_biSup disjoint_compl_right
  refine le_antisymm hw fun v hv ↦ ?_
  obtain ⟨u,hu,k,hk',rfl⟩ := Submodule.mem_sup.mp (show v ∈ W ⊔ A ⊔ K by rw [ht];exact Submodule.mem_top)
  obtain ⟨w,hw',a,ha',rfl⟩ := Submodule.mem_sup.mp hu
  rw [add_assoc] at hv ⊢
  have hm := (E.add_mem_iff_right (hw hw')).mp hv
  have hn : a+k ∈ F := by
    have ht' : θ (a+k) ∈ F := he hm
    rw [map_add,hk k hk'] at ht'
    have h₀ : D (θ a) = 0 := neg_eq_zero.mp (by rw [← hθ,ha a ha',map_zero])
    exact F.add_mem (hz _ (ha a ha')) ((F.add_mem_iff_right (hz _ h₀)).mp ht')
  rwa [Submodule.disjoint_def.mp hd _ hm hn,add_zero]

end Langlands.HarishChandra.Parabolic

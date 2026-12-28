import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.OneSidedSpectrum
import Mathlib.Tactic.Abel

/-! # An involution and the fixed space in a minimal sum -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Parabolic

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 1550000 in
/-- The two signs of the involution separate the zero weight space.

Blueprint: harish_chandra.fixed_minimal_sum
-/
theorem fixed_minimal_sum (D θ : End ℂ V) (W A K : Submodule ℂ V)
    (hθ : ∀ v, θ (D v) = -D (θ v))
    (hw : W ≤ ⨆ z ∈ {z : ℂ | 0 < z.re}, D.eigenspace z)
    (ha : ∀ a ∈ A, D a = 0 ∧ θ a = -a)
    (hk : ∀ k ∈ K, θ k = k) (ht : W ⊔ A ⊔ K = ⊤) :
    (∀ v, θ v = v → v ∈ K) ∧ (∀ v, θ v = -v → D v = 0 → v ∈ A) := by
  let S := {z : ℂ | 0 < z.re}
  let E := ⨆ z ∈ S, D.eigenspace z
  let F := ⨆ z ∈ Sᶜ, D.eigenspace z
  have he : E ≤ F.comap θ := by
    refine iSup₂_le fun c hc v hv ↦ ?_
    have h : -c ∈ Sᶜ := not_lt.mpr (neg_nonpos.mpr (le_of_lt (show 0 < c.re from hc)))
    change θ v ∈ F
    refine Submodule.mem_iSup_of_mem (-c) (Submodule.mem_iSup_of_mem h ?_)
    have hu := congrArg θ (End.mem_eigenspace_iff.mp hv)
    rw [hθ,map_smul,neg_eq_iff_eq_neg,← neg_smul] at hu
    exact End.mem_eigenspace_iff.mpr hu
  have hz (v : V) (h : D v = 0) : v ∈ F :=
    Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (show 0 ∈ Sᶜ by simp [S])
      (End.mem_eigenspace_iff.mpr (h.trans (zero_smul ℂ v).symm)))
  have hd : Disjoint E F := D.eigenspaces_iSupIndep.disjoint_biSup_biSup disjoint_compl_right
  have hs (v : V) (hv : D (v - θ v) = 0) : v ∈ A ⊔ K := by
    obtain ⟨u,hu,k,hk',rfl⟩ := Submodule.mem_sup.mp (show v ∈ W ⊔ A ⊔ K by rw [ht];exact Submodule.mem_top)
    obtain ⟨w,hw',a,ha',rfl⟩ := Submodule.mem_sup.mp hu
    have h := hz _ hv
    rw [map_add,map_add,(ha a ha').2,hk k hk'] at h
    have hf : w ∈ F := by
      have h' := F.sub_mem (F.add_mem (show θ w ∈ F from he (hw hw')) h)
        (F.add_mem (hz a (ha a ha').1) (hz a (ha a ha').1))
      convert h' using 1
      abel
    rw [Submodule.disjoint_def.mp hd _ (hw hw') hf,zero_add]
    exact Submodule.mem_sup.mpr ⟨a,ha',k,hk',rfl⟩
  have heq (v : V) (hv : v = -v) : v = 0 := by
    have h : (2 : ℂ) • v = 0 := by rw [two_smul,← sub_neg_eq_add,← hv,sub_self]
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  constructor
  · intro v h
    obtain ⟨a,ha',k,hk',rfl⟩ := Submodule.mem_sup.mp (hs v (by rw [h,sub_self,map_zero]))
    rw [map_add,(ha a ha').2,hk k hk',add_left_inj] at h
    rwa [heq a h.symm,zero_add]
  · intro v h hv
    obtain ⟨a,ha',k,hk',rfl⟩ := Submodule.mem_sup.mp (hs v (by rw [h,map_sub,map_neg,hv,neg_zero,sub_self]))
    rw [map_add,(ha a ha').2,hk k hk',neg_add,add_right_inj] at h
    rwa [heq k h,add_zero]

end Langlands.HarishChandra.Parabolic

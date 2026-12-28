import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Order.CompactlyGenerated.Basic

/-! # Separation of three spectral subspaces -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Parabolic

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem full_summand (U W A B : Submodule ℂ V) (hu : U ≤ A) (hw : W ≤ B)
    (ht : U ⊔ W = ⊤) (hd : Disjoint A B) : U = A := by
  refine le_antisymm hu fun v hv ↦ ?_
  obtain ⟨u,h₁,w,h₂,rfl⟩ := Submodule.mem_sup.mp (show v ∈ U ⊔ W by rw [ht]; exact Submodule.mem_top)
  have hz := Submodule.disjoint_def.mp hd _ ((A.add_mem_iff_right (hu h₁)).mp hv) (hw h₂)
  rwa [hz,add_zero]

/-- A sum contained in the three spectral subspaces exhausts the positive
and negative spaces, and the three summands are independent.

Blueprint: harish_chandra.three_signs
-/
theorem three_signs (D : End ℂ V) (U W Z : Submodule ℂ V) (ht : U ⊔ W ⊔ Z = ⊤)
    (hu : U ≤ ⨆ z ∈ {z : ℂ | 0 < z.re}, D.eigenspace z)
    (hw : W ≤ ⨆ z ∈ {z : ℂ | z.re < 0}, D.eigenspace z)
    (hz : Z ≤ D.eigenspace 0) :
    U = (⨆ z ∈ {z : ℂ | 0 < z.re}, D.eigenspace z) ∧
    W = (⨆ z ∈ {z : ℂ | z.re < 0}, D.eigenspace z) ∧
    Disjoint U W ∧ Disjoint (U ⊔ W) Z := by
  have h (S T : Set ℂ) (hs : 0 ∉ S) (hd : Disjoint S T) (L : Submodule ℂ V)
      (hl : L ≤ ⨆ z ∈ T, D.eigenspace z) :
      Disjoint (⨆ z ∈ S, D.eigenspace z) (L ⊔ Z) := by
    have h₁ : L ⊔ Z ≤ ⨆ z ∈ Sᶜ, D.eigenspace z := by
      refine sup_le (hl.trans (iSup₂_le fun z hzt ↦ le_iSup₂_of_le z ?_ le_rfl))
        (hz.trans (le_iSup₂_of_le 0 hs le_rfl))
      exact fun hzs ↦ Set.disjoint_left.mp hd hzs hzt
    exact (D.eigenspaces_iSupIndep.disjoint_biSup_biSup disjoint_compl_right).mono_right h₁
  have hd : Disjoint {z : ℂ | 0 < z.re} {z : ℂ | z.re < 0} :=
    Set.disjoint_left.mpr fun z hp hn ↦ lt_asymm (show 0 < z.re from hp) hn
  have h₁ := h _ _ (by simp) hd W hw
  have h₂ := h _ _ (by simp) hd.symm U hu
  refine ⟨full_summand _ _ _ _ hu le_rfl (by rw [← sup_assoc,ht]) h₁,
    full_summand _ _ _ _ hw le_rfl (by rw [← sup_assoc,sup_comm W U,ht]) h₂,
    h₁.mono hu le_sup_left,?_⟩
  refine ((D.eigenspaces_iSupIndep 0).mono hz (sup_le ?_ ?_)).symm
  · refine hu.trans (iSup₂_le fun z hp ↦ le_iSup₂_of_le z ?_ le_rfl)
    intro he
    subst z
    exact (lt_irrefl (0 : ℝ)) hp
  · refine hw.trans (iSup₂_le fun z hp ↦ le_iSup₂_of_le z ?_ le_rfl)
    intro he
    subst z
    exact (lt_irrefl (0 : ℝ)) hp

end Langlands.HarishChandra.Parabolic

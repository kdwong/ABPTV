import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.GradingMoment
import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.PositiveTranslates
import Mathlib.RingTheory.Finiteness.Bilinear

/-! # Polynomial moments on a finite part of a filtered module -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Osborne

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V]

/-- A family of compact test forms vanishes on a finite space if it
is obtained from a smaller space by strictly positive weight actions.

Blueprint: harish_chandra.moment_vanishing
-/
theorem moment_vanishing (A : End ℂ V) (B : ι → End ℂ V)
    (L F : Submodule ℂ V) (R : Submodule ℂ (Dual ℂ V))
    [Module.Finite ℂ F] [Module.Finite ℂ R]
    (hl : L ≤ F) (hb : F ≤ ⨆ j, L.map (B j))
    (h : ∀ j, ∃ (C : End ℂ V) (n : ℕ), 0 < n ∧
      A * B j = B j * (A + n) ∧ (A + n) * C = C * A ∧
      L ≤ F.comap C ∧ ∀ f ∈ R, f.comp (B j + C) ∈ R) :
    ∀ f ∈ R, ∀ v ∈ F, f v = 0 := by
  let S := Submodule.map₂ (moment A) R F
  have : Module.Finite ℂ S := Module.Finite.iff_fg.mpr
    (Submodule.FG.map₂ _ (Module.Finite.iff_fg.mp inferInstance) (Module.Finite.iff_fg.mp inferInstance))
  let U := ⨆ n : ℕ, S.map (translate ^ (n+1))
  have hu (n : ℕ) (hn : 0 < n) (g : Dual ℂ V) (hg : g ∈ R) (w : V) (hw : w ∈ F) :
      (translate ^ n) (moment A g w) ∈ U := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (le_iSup (fun n : ℕ ↦ S.map (translate ^ (n+1))) j)
      ⟨_,Submodule.apply_mem_map₂ _ hg hw,rfl⟩
  have hS : S ≤ U := by
    refine Submodule.map₂_le.mpr (fun f hf v hv ↦ ?_)
    suffices hh : F ≤ U.comap (moment A f) from hh hv
    refine hb.trans (iSup_le fun j ↦ Submodule.map_le_iff_le_comap.mpr fun w hw ↦ ?_)
    obtain ⟨C,n,hn,hB,hC,hL,hR⟩ := h j
    change moment A f (B j w) ∈ U
    have he : f.comp (B j) = f.comp (B j + C) - f.comp C := by
      ext x
      simp
    rw [moment_positive hB,he,map_sub,LinearMap.sub_apply,moment_negative hC,map_sub,
      ← End.mul_apply,← pow_add]
    exact U.sub_mem (hu n hn _ (hR f hf) w (hl hw)) (hu _ (Nat.add_pos_left hn _) f hf _ (hL hw))
  have hz := positive_translates S hS
  intro f hf v hv
  have he : moment A f v = 0 := hz.le (Submodule.apply_mem_map₂ _ hf hv)
  rw [← moment_one A,he,LinearMap.zero_apply]

end Langlands.HarishChandra.Osborne

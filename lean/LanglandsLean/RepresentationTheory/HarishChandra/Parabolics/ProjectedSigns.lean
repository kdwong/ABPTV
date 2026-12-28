import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RadicalProjection
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetRoots

/-! # Signs of restricted root spaces in a Levi -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a : l}

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The linear projection along the two radicals preserves the two signs.

Blueprint: harish_chandra.projected_signs
-/
theorem Opposite.projected_signs (ho : Opposite A B a) (z : l) {M N : Set l} {R S : Set g}
    (hn : ∀ Y ∈ N, e.b Y ∈ Submodule.span ℂ R)
    (hm : ∀ Y ∈ M, e.b Y ∈ Submodule.span ℂ S)
    (hr : ∀ Y ∈ R, ∃ c : ℝ, 0 < c ∧ ⁅e.b z,Y⁆ = (c : ℂ) • Y)
    (hs : ∀ Y ∈ S, ∃ c : ℝ, 0 < c ∧ ⁅-e.b z,Y⁆ = (c : ℂ) • Y) :
    (Submodule.span ℂ N ≤ ⨆ c ∈ {c : ℂ | 0 < c.re}, (ad ℂ l z).eigenspace c) ∧
    (Submodule.span ℂ M ≤ ⨆ c ∈ {c : ℂ | c.re < 0}, (ad ℂ l z).eigenspace c) := by
  obtain ⟨r,hr₀,_,_,he⟩ := ho.radical_projection
  have h (X : Set l) (Y : Set g) (T : Set ℂ) (hx : ∀ v ∈ X, e.b v ∈ Submodule.span ℂ Y)
      (hy : ∀ v ∈ Y, ∃ c ∈ T, ⁅e.b z,v⁆ = c • v) :
      Submodule.span ℂ X ≤ ⨆ c ∈ T, (ad ℂ l z).eigenspace c := by
    let V := ⨆ c ∈ T, (ad ℂ l z).eigenspace c
    have hu : Submodule.span ℂ Y ≤ V.comap r := by
      refine Submodule.span_le.mpr fun v hv ↦ ?_
      obtain ⟨c,hc,hv⟩ := hy _ hv
      change r v ∈ V
      refine Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hc ?_)
      rw [End.mem_eigenspace_iff,ad_apply,← he,hv,map_smul]
    refine Submodule.span_le.mpr fun v hv ↦ ?_
    have h₁ : r (e.b v) ∈ V := hu (hx v hv)
    rwa [hr₀] at h₁
  refine ⟨h _ _ _ hn ?_,h _ _ _ hm ?_⟩
  · intro Y hY
    obtain ⟨c,hc,h⟩ := hr Y hY
    exact ⟨c,hc,h⟩
  · intro Y hY
    obtain ⟨c,hc,h⟩ := hs Y hY
    rw [neg_lie,neg_eq_iff_eq_neg] at h
    exact ⟨-(c : ℂ),neg_lt_zero.mpr hc,by rw [neg_smul,h]⟩

end Langlands.HarishChandra.Parabolic

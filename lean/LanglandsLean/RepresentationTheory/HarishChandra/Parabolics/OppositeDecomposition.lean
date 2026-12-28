import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicSplitting
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Tactic.Abel

/-! # Direct sum with the opposite nilradical -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a : l}

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem inclusion_eigenspaces (S : Set ℂ)
    (h : LinearMap.ker A.r.toLinearMap ≤ Submodule.span ℂ
      {Y : p | A.r Y = 0 ∧ ∃ c : ℝ, (c : ℂ) ∈ S ∧ ⁅A.t a,Y⁆ = (c : ℂ) • Y})
    (Y : p) (hY : A.r Y = 0) :
    A.j Y ∈ ⨆ z ∈ S, (ad ℂ g (e.b a)).eigenspace z := by
  let V := ⨆ z ∈ S, (ad ℂ g (e.b a)).eigenspace z
  have hl : LinearMap.ker A.r.toLinearMap ≤ V.comap A.j.toLinearMap := by
    refine h.trans (Submodule.span_le.mpr ?_)
    rintro x ⟨_, c, hc, hx⟩
    apply Submodule.mem_iSup_of_mem (c : ℂ)
    apply Submodule.mem_iSup_of_mem hc
    rw [Module.End.mem_eigenspace_iff]
    change ⁅e.b a,A.j x⁆ = (c : ℂ) • A.j x
    rw [← A.jt, ← A.j.map_lie, hx, map_smul]
  exact hl (show Y ∈ LinearMap.ker A.r.toLinearMap from hY)

set_option maxHeartbeats 650000 in
/-- A parabolic plus the nilradical of its opposite is the whole
Lie algebra, and the sum is direct.

Blueprint: harish_chandra.opposite_decomposition
-/
theorem Opposite.decomposition (h : Opposite A B a) :
    ∃ u : (q × A.r.ker) ≃ₗ[ℂ] g, ∀ Y (Z : A.r.ker), u (Y,Z) = B.j Y + A.j Z.val := by
  let D := ad ℂ g (e.b a)
  let S := {z : ℂ | 0 < z.re}
  let T := {z : ℂ | z.re ≤ 0}
  let U := ⨆ z ∈ S, D.eigenspace z
  let W := ⨆ z ∈ T, D.eigenspace z
  have hd : Disjoint U W := D.eigenspaces_iSupIndep.disjoint_biSup_biSup
    (Set.disjoint_left.mpr fun z hs ht ↦ (not_lt.mpr (show z.re ≤ 0 from ht)) hs)
  have hp (Z : A.r.ker) : A.j Z.val ∈ U := by
    refine inclusion_eigenspaces S (A := A) (a := a) ?_ _ Z.property
    exact h.positive.trans (Submodule.span_mono (by simp [S]))
  have hm (Y : q) : B.j Y ∈ W := by
    have h₁ : B.j (Y - B.t (B.r Y)) ∈ W := by
      refine inclusion_eigenspaces T (A := B) (a := a) ?_ _ (by rw [map_sub, B.rt, sub_self])
      refine h.negative.trans (Submodule.span_mono ?_)
      rintro X ⟨hx, c, hc, he⟩
      exact ⟨hx, c, by simpa [T] using hc.le, he⟩
    have h₂ : e.b (B.r Y) ∈ W := by
      apply Submodule.mem_iSup_of_mem (0 : ℂ)
      apply Submodule.mem_iSup_of_mem (show (0 : ℂ) ∈ T by simp [T])
      rw [Module.End.mem_eigenspace_iff, zero_smul]
      change ⁅e.b a,e.b (B.r Y)⁆ = 0
      rw [← e.b.map_lie, h.central, map_zero]
    rw [map_sub, B.jt] at h₁
    exact (W.sub_mem_iff_left h₂).mp h₁
  let f := B.j.toLinearMap.coprod (A.j.toLinearMap.comp A.r.ker.toSubmodule.subtype)
  have hi : Function.Injective f := by
    refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_)
    rintro ⟨Y,Z⟩ (he : B.j Y + A.j Z.val = 0)
    have hz : A.j Z.val = -B.j Y := eq_neg_of_add_eq_zero_right he
    have hz' := Submodule.disjoint_def.mp hd _ (hp Z) (show A.j Z.val ∈ W by rw [hz]; exact W.neg_mem (hm Y))
    rw [hz', add_zero] at he
    exact Prod.ext (B.injective (he.trans (map_zero B.j).symm))
      (Subtype.ext (A.injective (hz'.trans (map_zero A.j).symm)))
  have hs : Function.Surjective f := by
    intro X
    obtain ⟨Y, Z, hx⟩ := h.sum X
    let u : A.r.ker := ⟨Y - A.t (A.r Y), by
      change A.r (Y - A.t (A.r Y)) = 0
      rw [map_sub, A.rt, sub_self]⟩
    refine ⟨(Z + B.t (A.r Y), u), ?_⟩
    change B.j (Z + B.t (A.r Y)) + A.j (Y - A.t (A.r Y)) = X
    rw [hx, map_add, map_sub, B.jt, A.jt]
    abel
  exact ⟨LinearEquiv.ofBijective f ⟨hi, hs⟩, fun _ _ ↦ rfl⟩

end Langlands.HarishChandra.Parabolic

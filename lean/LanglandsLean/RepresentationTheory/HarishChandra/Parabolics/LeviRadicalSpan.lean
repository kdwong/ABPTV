import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedSemisimple
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RadicalProjection

/-! # The split centralizer and both minimal radicals in the Levi -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a : l}

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 1200000 in
/-- Project a spanning family of both ambient radicals and the centralizer to
the three corresponding terms in the common Levi.

Blueprint: harish_chandra.levi_radical_span
-/
theorem Opposite.levi_radical_span (ho : Opposite A B a) {I : Type*} (Z : I → l)
    {N M : Set l} (x : I) (hx : Z x = a)
    (h : Submodule.span ℂ (A.positiveDirections a ∪ e.b '' N) ⊔
      Submodule.span ℂ (B.positiveDirections (-a) ∪ e.b '' M) ⊔
      (⨅ y, LinearMap.ker (ad ℂ g (e.b (Z y)))) = ⊤) :
    Submodule.span ℂ N ⊔ Submodule.span ℂ M ⊔
      (⨅ y, LinearMap.ker (ad ℂ l (Z y))) = ⊤ := by
  obtain ⟨r,hr,hA,hB,_⟩ := ho.radical_projection
  let T := Submodule.span ℂ N ⊔ Submodule.span ℂ M ⊔
    (⨅ y, LinearMap.ker (ad ℂ l (Z y)))
  have he : ⊤ ≤ T.comap r := by
    rw [← h]
    refine sup_le (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)) ?_
    · intro Y hy
      change r Y ∈ T
      rcases hy with hY | ⟨U,hU,rfl⟩
      · rw [hA _ hY]
        exact T.zero_mem
      · rw [hr]
        exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span hU))
    · intro Y hy
      change r Y ∈ T
      rcases hy with hY | ⟨U,hU,rfl⟩
      · rw [hB _ hY]
        exact T.zero_mem
      · rw [hr]
        exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span hU))
    · intro Y hY
      have hc (y) : ⁅e.b (Z y),Y⁆ = 0 := (Submodule.mem_iInf _).mp hY y
      obtain ⟨U,rfl⟩ := (ho.centralizer Y).mp (by rw [← hx]; exact hc x)
      rw [Submodule.mem_comap,hr]
      refine Submodule.mem_sup_right ((Submodule.mem_iInf _).mpr fun y ↦ ?_)
      change ⁅Z y,U⁆ = 0
      apply e.faithful
      rw [e.b.map_lie,hc,map_zero]
  apply top_unique
  intro U _
  have hu : r (e.b U) ∈ T := he Submodule.mem_top
  rwa [hr] at hu

end Langlands.HarishChandra.Parabolic

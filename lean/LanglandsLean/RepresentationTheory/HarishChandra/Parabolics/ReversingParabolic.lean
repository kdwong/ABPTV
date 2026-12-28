import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedNilradical
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedSemisimple
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ReversingCompactLevi
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.ConjugateEmbeddings

/-! # The parabolic, Levi and projections under a grading reversal -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a : l}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : K}

/-- A grading reversal carries the positive radical into its opposite.

Blueprint: harish_chandra.reversing_parabolic
-/
theorem Opposite.reversing_radical (ho : Opposite A B a)
    (hk : P.adjoint k (e.b a) = -e.b a) (X : p) (hx : A.r X = 0) :
    ∃ Y : q, P.adjoint k (A.j X) = B.j Y ∧ B.r Y = 0 := by
  have h : Submodule.span ℂ (A.positiveDirections a) ≤
      (Submodule.span ℂ (B.positiveDirections (-a))).comap (P.adjoint k) := by
    rw [ho.graded_nilradical,ho.symm.graded_nilradical]
    refine iSup₂_le fun c hc x hx ↦ Submodule.mem_iSup_of_mem c
      (Submodule.mem_iSup_of_mem hc ?_)
    rw [End.mem_eigenspace_iff,ad_apply,map_neg,← hk,← P.map_lie]
    rw [End.mem_eigenspace_iff,ad_apply] at hx
    rw [hx,map_smul]
  rw [← ho.radical_range,← ho.symm.radical_range] at h
  obtain ⟨Y,hY⟩ := h (show A.j X ∈ LinearMap.range
    (A.j.toLinearMap.comp A.r.ker.toSubmodule.subtype) from ⟨⟨X,hx⟩,rfl⟩)
  exact ⟨Y.val,hY.symm,Y.property⟩

private theorem preserves_levi (ho : Opposite A B a)
    (hk : P.adjoint k (e.b a) = -e.b a) (X : l) :
    ∃ Y, P.adjoint k (e.b X) = e.b Y := by
  apply (ho.centralizer _).mp
  have h := P.map_lie k (e.b a) (e.b X)
  rw [← e.b.map_lie,ho.central,map_zero,map_zero,hk,neg_lie] at h
  exact neg_eq_zero.mp h.symm

private theorem maps_parabolic (ho : Opposite A B a)
    (hk : P.adjoint k (e.b a) = -e.b a) (X : p) :
    ∃ Y, P.adjoint k (A.j X) = B.j Y ∧ P.adjoint k (e.b (A.r X)) = e.b (B.r Y) := by
  obtain ⟨Z,hz⟩ := preserves_levi ho hk (A.r X)
  obtain ⟨W,hw,hW⟩ := ho.reversing_radical hk (X - A.t (A.r X))
    (by rw [map_sub,A.rt,sub_self])
  rw [map_sub,A.jt,map_sub,hz] at hw
  exact ⟨W + B.t Z,by rw [map_add,B.jt,← hw,sub_add_cancel],
    by rw [map_add,B.rt,hW,zero_add,hz]⟩

set_option maxHeartbeats 1400000 in
/-- Reversing the grading determines isomorphisms of the two parabolics
and the common Levi, compatible with the projections.

Blueprint: harish_chandra.reversing_parabolic
-/
theorem Opposite.reversing_parabolic (ho : Opposite A B a)
    (hk : P.adjoint k (e.b a) = -e.b a) :
    ∃ (u : p ≃ₗ⁅ℂ⁆ q) (f : l ≃ₗ⁅ℂ⁆ l),
      (∀ X, P.adjoint k (e.b X) = e.b (f X)) ∧
      (∀ X, P.adjoint k (A.j X) = B.j (u X)) ∧ ∀ X, B.r (u X) = f (A.r X) := by
  obtain ⟨f,hf⟩ := conjugate_embeddings P e.b e.b e.faithful e.faithful k
    (preserves_levi ho hk) (preserves_levi ho (reverses_inverse hk))
  have hi : P.adjoint k⁻¹ (e.b (-a)) = -e.b (-a) := by
    rw [map_neg,map_neg,reverses_inverse hk]
  obtain ⟨u,hu⟩ := conjugate_embeddings P A.j B.j A.injective B.injective k
    (fun X ↦ (maps_parabolic ho hk X).imp fun _ h ↦ h.1)
    (fun Y ↦ (maps_parabolic ho.symm hi Y).imp fun _ h ↦ h.1)
  refine ⟨u,f,hf,hu,fun X ↦ ?_⟩
  obtain ⟨Y,hY,he⟩ := maps_parabolic ho hk X
  rw [B.injective ((hu X).symm.trans hY)]
  exact e.faithful (he.symm.trans (hf _))

end Langlands.HarishChandra.Parabolic

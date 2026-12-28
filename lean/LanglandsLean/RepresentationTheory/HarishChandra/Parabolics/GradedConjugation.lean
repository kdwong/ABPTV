import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedGraph
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.ConjugateEmbeddings

/-! # Conjugating two graded parabolics with the same Levi -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a b : l} {k : K}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem maps_zero_part
    (ha : ∀ X, ⁅e.b a,X⁆ = 0 ↔ ∃ Y, e.b Y = X)
    (hb : ∀ X, ⁅e.b b,X⁆ = 0 ↔ ∃ Y, e.b Y = X)
    (hk : P.adjoint k (e.b a) = e.b b) (X : l) :
    ∃ Y, P.adjoint k (e.b X) = e.b Y := by
  apply Exists.imp (fun _ h ↦ Eq.symm h)
  apply (hb _).mp
  rw [← hk,← P.map_lie,(ha _).mpr ⟨X,rfl⟩,map_zero]

private theorem maps_graded_graph
    (hA : A.IsGradedBy a) (hB : B.IsGradedBy b)
    (hk : P.adjoint k (e.b a) = e.b b)
    (f : l → l) (hf : ∀ X, P.adjoint k (e.b X) = e.b (f X)) (X : p) :
    ∃ Y, B.j Y = P.adjoint k (A.j X) ∧ B.r Y = f (A.r X) := by
  apply (hB _ _).mpr
  rw [← hk,← hf,← map_sub]
  exact positivePart_map (PairEmbedding.inner P k).b ((hA.projection X _).mp rfl)

set_option maxHeartbeats 1450000 in
/-- Conjugation identifies the parabolics and intertwines their Levi projections.

Blueprint: harish_chandra.graded_conjugation
-/
theorem Splitting.IsGradedBy.conjugate (hA : A.IsGradedBy a) (hB : B.IsGradedBy b)
    (ha : ∀ X, ⁅e.b a,X⁆ = 0 ↔ ∃ Y, e.b Y = X)
    (hb : ∀ X, ⁅e.b b,X⁆ = 0 ↔ ∃ Y, e.b Y = X)
    (hk : P.adjoint k (e.b a) = e.b b) :
    ∃ (u : p ≃ₗ⁅ℂ⁆ q) (f : l ≃ₗ⁅ℂ⁆ l),
      (∀ X, P.adjoint k (e.b X) = e.b (f X)) ∧
      (∀ X, B.j (u X) = P.adjoint k (A.j X)) ∧ ∀ X, B.r (u X) = f (A.r X) := by
  have hi : P.adjoint k⁻¹ (e.b b) = e.b a := by
    rw [← hk,← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]
  obtain ⟨f,hf⟩ := conjugate_embeddings P e.b e.b e.faithful e.faithful k
    (maps_zero_part ha hb hk) (maps_zero_part hb ha hi)
  have hf' (X) : P.adjoint k⁻¹ (e.b X) = e.b (f.symm X) := by
    obtain ⟨Y,rfl⟩ := f.surjective X
    change P.adjoint k⁻¹ (e.b (f Y)) = e.b (f.symm (f Y))
    rw [f.symm_apply_apply,← hf,← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]
  obtain ⟨u,hu⟩ := conjugate_embeddings P A.j B.j A.injective B.injective k
    (fun X ↦ (maps_graded_graph hA hB hk f hf X).imp fun _ h ↦ h.1.symm)
    (fun Y ↦ (maps_graded_graph hB hA hi f.symm hf' Y).imp fun _ h ↦ h.1.symm)
  refine ⟨u,f,hf,fun X ↦ (hu X).symm,fun X ↦ ?_⟩
  obtain ⟨Y,hY,hY'⟩ := maps_graded_graph hA hB hk f hf X
  rw [B.injective ((hu X).symm.trans hY.symm),hY']

end Langlands.HarishChandra.Parabolic

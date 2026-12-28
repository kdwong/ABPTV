import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositiveSplitting
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedOpposition

/-! # Existence of a pair of opposite graded parabolics -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {a : l}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The subalgebra of nonnegative weights admits the graded splitting.

Blueprint: harish_chandra.exist_graded_opposite
-/
theorem exists_graded (e : PairEmbedding Q P)
    (hf : ∀ k, Q.adjoint k a = a) (ha : ∀ Z : l, ⁅a,Z⁆ = 0)
    (hz : ∀ X : g, ⁅e.b a,X⁆ = 0 → ∃ Y, e.b Y = X)
    (hd : ⊤ ≤ Submodule.span ℂ {Y : g | ∃ r : ℝ, ⁅e.b a,Y⁆ = (r : ℂ) • Y})
    (hk : ∀ X U, e.b X = P.embedding U → ∃ Z, e.di Z = U)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X)
    (ht : θ (e.b a) = -e.b a) :
    ∃ S : LieSubalgebra ℂ g, ∃ A : Splitting e S, A.IsGradedBy a := by
  obtain ⟨S,A,hj,hS,hr⟩ := positive_splitting e hf ha hz hd hk θ hi hθ ht
  refine ⟨S,A,fun X Y ↦ ?_⟩
  rw [hj]
  constructor
  · rintro ⟨Z,rfl,hZ⟩
    exact (hr Z Y).mp hZ
  intro h
  let Z : S := ⟨X,(hS X).mpr ⟨Y,h⟩⟩
  exact ⟨Z,rfl,(hr Z Y).mpr h⟩

set_option maxHeartbeats 1200000 in
/-- The opposite pair on the same Levi is obtained by reversing the grading.

Blueprint: harish_chandra.exist_graded_opposite
-/
theorem exists_graded_opposite (e : PairEmbedding Q P)
    (hf : ∀ k, Q.adjoint k a = a) (ha : ∀ Z : l, ⁅a,Z⁆ = 0)
    (hz : ∀ X : g, ⁅e.b a,X⁆ = 0 → ∃ Y, e.b Y = X)
    (hd : ⊤ ≤ Submodule.span ℂ {Y : g | ∃ r : ℝ, ⁅e.b a,Y⁆ = (r : ℂ) • Y})
    (hk : ∀ X U, e.b X = P.embedding U → ∃ Z, e.di Z = U)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X)
    (ht : θ (e.b a) = -e.b a) :
    ∃ S T : LieSubalgebra ℂ g, ∃ (A : Splitting e S) (B : Splitting e T),
      A.IsGradedBy a ∧ B.IsGradedBy (-a) ∧ Opposite A B a := by
  obtain ⟨S,A,hA⟩ := exists_graded e hf ha hz hd hk θ hi hθ ht
  have hf' (k) : Q.adjoint k (-a) = -a := by rw [map_neg,hf]
  have ha' (Z : l) : ⁅-a,Z⁆ = 0 := by rw [neg_lie,ha,neg_zero]
  have hz' (X : g) (h : ⁅e.b (-a),X⁆ = 0) : ∃ Y, e.b Y = X := by
    rw [map_neg,neg_lie,neg_eq_zero] at h
    exact hz X h
  have hd' : ⊤ ≤ Submodule.span ℂ {Y : g | ∃ r : ℝ, ⁅e.b (-a),Y⁆ = (r : ℂ) • Y} := by
    refine hd.trans (Submodule.span_mono ?_)
    rintro Y ⟨r,he⟩
    exact ⟨-r,by rw [map_neg,neg_lie,he,Complex.ofReal_neg,neg_smul]⟩
  obtain ⟨T,B,hB⟩ := exists_graded e hf' ha' hz' hd' hk θ hi hθ (by rw [map_neg,map_neg,ht])
  exact ⟨S,T,A,B,hA,hB,graded_opposition hf ha hz hd hA hB⟩

end Langlands.HarishChandra.Parabolic

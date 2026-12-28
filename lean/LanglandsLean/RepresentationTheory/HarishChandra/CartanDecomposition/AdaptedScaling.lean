import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactForm

/-! # The common scaling in the adapted bracket relations -/

noncomputable section

open Langlands.RealCoveringGroups Module LieAlgebra
open scoped Classical InnerProductSpace

namespace Langlands.HarishChandra.Casimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {I : Type*} [Fintype I]

set_option maxHeartbeats 1450000 in
/-- The common scaling enforces the numerical lower bound without altering the grading signs.

Blueprint: harish_chandra.adapted_scaling
-/
theorem adapted_scaling (z : I → P.group.Lie) (X : I → g)
    (d a : I → I → I → ℝ) (h : I) (H : g) (s : I → ℝ) (t : ℝ)
    (hd : ∀ i j, ⁅P.embedding (z i),P.embedding (z j)⁆ =
      ∑ k, d i j k • P.embedding (z k))
    (ha : ∀ i j, ⁅P.embedding (z i),X j⁆ = ∑ k, a i j k • X k)
    (hsk : ∀ i j k, a i j k = -a i k j) (hi : ∀ i k, i ≠ k → a i h k = 0)
    (hg : ∀ i, 1 ≤ 2 * (t * a i h i) ∨ (a i h i = 0 ∧ (z i = 0 ∨ X i = 0)))
    (hs : ∀ i, 0 ≤ s i)
    (hZ : ∀ i, ⁅H,P.embedding (z i)⁆ = -s i • X i)
    (hX : ∀ i, ⁅H,X i⁆ = -s i • P.embedding (z i)) :
    IsAdapted P (fun i ↦ t • z i) (fun i ↦ t • X i)
      (fun i j k ↦ t * d i j k) (fun i j k ↦ t * a i j k) h ∧
    ∀ i, ∃ r : ℝ, 0 ≤ r ∧
      ⁅H,t • X i - P.embedding (t • z i)⁆ = (r : ℂ) • (t • X i - P.embedding (t • z i)) := by
  have hl (Y Z : g) (B : I → g) (b : I → ℝ) (hb : ⁅Y,Z⁆ = ∑ k, b k • B k) :
      ⁅t • Y,t • Z⁆ = ∑ k, ((t * b k : ℝ) : ℂ) • t • B k := by
    simp only [← Complex.coe_smul] at hb ⊢
    rw [smul_lie,lie_smul,hb,Finset.smul_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.ofReal_mul,smul_smul,smul_smul,smul_smul]
    congr 1
    ac_rfl
  have he (i) : P.embedding (t • z i) = t • P.embedding (z i) := by
    rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
  refine ⟨⟨fun i j ↦ ?_,fun i j ↦ ?_,fun i j k ↦ ?_,fun i k hik ↦ ?_,fun i ↦ ?_⟩,fun i ↦ ?_⟩
  · simp only [he]
    exact hl _ _ _ _ (hd i j)
  · rw [he]
    exact hl _ _ _ _ (ha i j)
  · rw [hsk i j k,mul_neg]
  · rw [hi i k hik,mul_zero]
  · rcases hg i with h | ⟨h,h'⟩
    · exact Or.inl h
    exact Or.inr ⟨by rw [h,mul_zero],h'.imp (fun e ↦ by rw [e,smul_zero])
      (fun e ↦ by rw [e,smul_zero])⟩
  refine ⟨s i,hs i,?_⟩
  rw [he,← smul_sub,← Complex.coe_smul,lie_smul,lie_sub,hX,hZ,neg_smul,neg_smul,
    neg_sub_neg,← smul_sub,← Complex.coe_smul,smul_comm]

end Langlands.HarishChandra.Casimir

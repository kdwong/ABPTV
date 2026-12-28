import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactConjugation

/-! # The unique change of realization with prescribed evaluation -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {Ω V E : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  {ν : Ω → LieCharacter ℂ l} {d : Ω → l →ₗ⁅ℂ⁆ Module.End ℂ E}
  {σ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V} {q : IntertwiningMap (ρ.comp e.i) τ}
  (h : IsCompactFamily P A.j A.r ν d σ q) (k : K)

include h
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] PairInduction.additive

set_option maxHeartbeats 1700000 in
/-- The left translation formula in normalized algebraic induction.

Blueprint: harish_chandra.conjugate_equivalence
-/
theorem IsCompactFamily.conjugate_equiv (z : Ω) :
    ∃! α : Representation.Equiv (joint ρ (σ z))
      (induction A.r (ν z) τ (d z) P ((PairEmbedding.inner P k).comp e).i
        (A.conjugate k).j).obj.ρ,
      ∀ v, compact_evaluation P ((PairEmbedding.inner P k).comp e).i
        (A.conjugate k).j A.r (ν z) τ (d z) (α v) = q (ρ k⁻¹ v) := by
  obtain ⟨q',hq,h'⟩ := h.conjugate k
  obtain ⟨α,hα⟩ := h'.equiv (A.conjugate k).sum z
  refine ⟨α,fun v ↦ (hα v).trans (hq v),?_⟩
  intro β hβ
  let J := induction A.r (ν z) τ (d z) P ((PairEmbedding.inner P k).comp e).i
    (A.conjugate k).j
  ext1
  funext v
  refine sub_eq_zero.mp (compact_evaluation_separates P ((PairEmbedding.inner P k).comp e).i
    (A.conjugate k).j A.r (ν z) τ (d z)
    (A.conjugate k).sum (β v - α v) ?_)
  intro x
  have he (f : Representation.Equiv (joint ρ (σ z)) J.obj.ρ) :
      J.compact x (f v) = f (ρ x v) :=
    (f.toIntertwiningMap.isIntertwining _ _ (FreeMonoid.of (.inl x)) v).symm
  rw [map_sub,map_sub,he β,he α,hβ,hα,hq,sub_self]

end Langlands.HarishChandra.Parabolic

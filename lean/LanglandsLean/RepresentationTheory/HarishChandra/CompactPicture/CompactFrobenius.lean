import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactRealization

/-! # Reciprocity for any full compact realization -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Representation

namespace Langlands.HarishChandra.Parabolic

open PairInduction

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K p l g V W E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} {δ : g →ₗ⁅ℂ⁆ Module.End ℂ W}
  {η : Representation ℂ H E} {i : H →* K} (j : p →ₗ⁅ℂ⁆ g)
  (r : p →ₗ⁅ℂ⁆ l) (ν : LieCharacter ℂ l) (d : l →ₗ⁅ℂ⁆ Module.End ℂ E)

private def restriction_map (q : IntertwiningMap (ρ.comp i) η)
    (h : ∀ Y v, q (σ (j Y) v) = action r ν d Y (q v)) :
    IntertwiningMap ((joint ρ σ).comp (inclusion i j)) (joint η (action r ν d)) := by
  have he : (joint ρ σ).comp (inclusion i j) = joint (ρ.comp i) (σ.comp j) :=
    FreeMonoid.hom_eq (by rintro (_|_) <;> rfl)
  let b : Hom (ρ.comp i) (σ.comp j) η (action r ν d) :=
    mkHom q.toLinearMap (q.isIntertwining _ _) h
  exact ⟨q.toLinearMap,fun w ↦ by rw [he]; exact b.isIntertwining' w⟩

set_option quotPrecheck false
local notation "J" => (inclusion i j)
local notation "M" => (joint η (action r ν d))

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The isomorphism with the algebraic induction identifies evaluations.

Blueprint: harish_chandra.compact_frobenius
-/
theorem equivalence_of_compact (hs : ∀ X, ∃ Y Z, X = j Y + P.embedding Z)
    (hW : IsGKModule P τ δ) (q : IntertwiningMap (τ.comp i) η)
    (hq : ∀ Y v, q (δ (j Y) v) = action r ν d Y (q v))
    (hi : ∀ v, (∀ k, q (τ k v) = 0) → v = 0)
    (hf : ∀ f, IsCompactSection P.group i η f → ∃ v, ∀ k, q (τ k v) = f k) :
    ∃ T : Representation.Equiv (joint τ δ) (induction r ν η d P i j).obj.ρ,
      ∀ v, evaluation P J M (T v) = q v := by
  let b := restriction_map j r ν d q hq
  exact ⟨(lift P J M (relations_joint hW) b).ofBijective
    (bijective_of_compact hW i η j r ν d hs b hi hf),evaluation_lift P J M (relations_joint hW) b⟩

set_option maxHeartbeats 1150000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Compact values characterize the target of Frobenius reciprocity.

Blueprint: harish_chandra.compact_frobenius
-/
theorem compact_frobenius (hs : ∀ X, ∃ Y Z, X = j Y + P.embedding Z)
    (hV : IsGKModule P ρ σ) (hW : IsGKModule P τ δ)
    (q : IntertwiningMap (τ.comp i) η)
    (hq : ∀ Y v, q (δ (j Y) v) = action r ν d Y (q v))
    (hi : ∀ v, (∀ k, q (τ k v) = 0) → v = 0)
    (hf : ∀ f, IsCompactSection P.group i η f → ∃ v, ∀ k, q (τ k v) = f k)
    (a : IntertwiningMap (ρ.comp i) η)
    (ha : ∀ Y v, a (σ (j Y) v) = action r ν d Y (a v)) :
    ∃! T : Hom ρ σ τ δ, ∀ v, q (T v) = a v := by
  obtain ⟨F,hF⟩ := equivalence_of_compact j r ν d hs hW q hq hi hf
  let c := restriction_map j r ν d a ha
  let U := lift P J M (relations_joint hV) c
  let T := F.symm.toIntertwiningMap.comp U
  have he (v) : q (T v) = a v := by
    have h := hF (T v)
    have ht : F (T v) = U v := F.apply_symm_apply _
    rw [← h, ht]
    exact evaluation_lift P J M (relations_joint hV) c v
  refine ⟨T,he,fun B hb ↦ DFunLike.ext _ _ fun v ↦ sub_eq_zero.mp (hi _ fun k ↦ ?_)⟩
  have hB : τ k (B v) = B (ρ k v) := ((Hom.group B).isIntertwining _ _ k v).symm
  have hT : τ k (T v) = T (ρ k v) := ((Hom.group T).isIntertwining _ _ k v).symm
  rw [map_sub,hB,hT,map_sub,hb,he,sub_self]

end Langlands.HarishChandra.Parabolic

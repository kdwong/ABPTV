import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.EvaluationSurjective
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.CompactPairing
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IsCompactFamily
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactFrobenius

/-! # Compact induction of a single operator -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω H K p l g V E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {ν : Ω → LieCharacter ℂ l}
  {ρ : Representation ℂ K V} {η : Representation ℂ H E}
  {d b : Ω → l →ₗ⁅ℂ⁆ End ℂ E} {σ δ : Ω → g →ₗ⁅ℂ⁆ End ℂ V}
  {r q : IntertwiningMap (ρ.comp e.i) η}
  (h : IsCompactFamily P A.j A.r ν d σ r)
  (k : IsCompactFamily P A.j A.r ν b δ q)

include h k

set_option maxHeartbeats 950000 in
/-- A compact map defined by applying the inner map to the values of
sections is an infinitesimal intertwiner at every allowed parameter.

Blueprint: harish_chandra.compact_induced_map
-/
theorem compact_induced_lie (z : Ω) (F : η.IntertwiningMap η)
    (B : ρ.IntertwiningMap ρ) (he : ∀ v, q (B v) = F (r v))
    (hl : ∀ X u, F (d z X u) = b z X (F u)) :
    ∀ X v, B (σ z X v) = δ z X (B v) := by
  have hcov (Y v) : (F.comp r) (σ z (A.j Y) v) =
      action A.r (ν z) (b z) Y ((F.comp r) v) := by
    change F (r (σ z (A.j Y) v)) = action A.r (ν z) (b z) Y (F (r v))
    rw [h.parabolic]
    change F (d z (A.r Y) (r v) + (ν z (A.r Y) + halfTrace A.r Y) • r v) =
      b z (A.r Y) (F (r v)) + (ν z (A.r Y) + halfTrace A.r Y) • F (r v)
    rw [map_add,hl,map_smul]
  obtain ⟨T,hT,_⟩ := compact_frobenius A.j A.r (ν z) (b z) A.sum
    (h.compatible z) (k.compatible z) q (k.parabolic z) k.separates k.full (F.comp r) hcov
  have eq (v) : B v = T v := by
    apply sub_eq_zero.mp
    refine k.separates _ fun a ↦ ?_
    have ht : ρ a (T v) = T (ρ a v) := ((Hom.group T).isIntertwining _ _ a v).symm
    rw [map_sub,← B.isIntertwining,ht,map_sub,he,hT]
    exact sub_self _
  intro X v
  rw [eq,eq,Hom.lie]

omit k in
/-- The outer compact evaluation is surjective for any inducing
Harish-Chandra pair module, including an infinite-dimensional one.

Blueprint: harish_chandra.compact_induced_map
-/
theorem compact_induced_onto (x : Ω) (hd : IsGKModule Q η (d x)) :
    Function.Surjective r := by
  intro u
  obtain ⟨f,hf,hu⟩ := section_at_identity e.i hd.1 e.pull e.point e.closed Q.reductive u
  obtain ⟨v,hv⟩ := h.full f hf
  exact ⟨v,by simpa only [map_one,End.one_apply] using (hv 1).trans hu⟩

end Langlands.HarishChandra.Parabolic

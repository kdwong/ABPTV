import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactFrobenius
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CokernelInduction

/-! # Quotients of compact sections annihilating an intertwining operator -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic.Splitting

open Jacquet PairInduction
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K p l g E V Y Z : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup Y] [Module ℂ Y]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  (A : Splitting e p) (ν : LieCharacter ℂ l)
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E} [(joint τ d).IsIrreducible]
  {σ : Representation ℂ K V} {ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {π : Representation ℂ K Z} {δ : g →ₗ⁅ℂ⁆ Module.End ℂ Z}

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "ε" => (compact_evaluation P e.i A.j A.r ν τ d)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {η : Representation ℂ K Y} {γ : g →ₗ⁅ℂ⁆ Module.End ℂ Y}
  (hY : IsGKModule P η γ) (ev : IntertwiningMap (η.comp e.i) τ)
  (hev : ∀ Z v, ev (γ (A.j Z) v) = action A.r ν d Z (ev v))
  (hi : ∀ v, (∀ k, ev (η k v) = 0) → v = 0)
  (hv : ∀ f, IsCompactSection P.group e.i τ f → ∃ v, ∀ k, ev (η k v) = f k)

include hY hev hi hv

/-- The image of any nonzero map evaluates onto the inducing representation.

Blueprint: harish_chandra.compact_quotient
-/
theorem compact_range (f : Hom σ ρ η γ) (hf : f ≠ 0) :
    Function.Surjective (ev.toLinearMap.comp f.toLinearMap) := by
  obtain ⟨α,hα⟩ := equivalence_of_compact A.j A.r ν d A.sum hY ev hev hi hv
  let u : Hom σ ρ (I).compact (I).differential :=
    ⟨(α.toIntertwiningMap.comp f).toLinearMap,fun w ↦ by
      rw [GK.joint_eq (I)]
      exact (α.toIntertwiningMap.comp f).isIntertwining' w⟩
  have hu : u ≠ 0 := by
    intro h
    apply hf
    refine DFunLike.ext _ _ fun x ↦ α.injective ?_
    change u x = α 0
    rw [h,map_zero]
    rfl
  intro x
  obtain ⟨v,he⟩ := A.evaluate_range ν u hu x
  exact ⟨v,(hα (f v)).symm.trans he⟩

/-- The upper estimate after removing the image is independent of the realization.

Blueprint: harish_chandra.compact_quotient
-/
theorem compact_exponent (f : Hom σ ρ η γ) (hf : f ≠ 0)
    (q : Hom η γ π δ) (hq : Function.Surjective q)
    (he : ∀ v, q (f v) = 0) {a : p} {N : Set g} {S : Set ℝ} {b : ℝ}
    (h : HasWeightFiltration (γ (A.j a)) (γ '' N) (LinearMap.ker ev.toLinearMap) S)
    (hb : ∀ r ∈ S, r < b) {w : ℂ} (hw : w ∈ exponents (δ (A.j a)) (δ '' N)) :
    w.re < b := by
  refine h.quotient hb f.toLinearMap q.toLinearMap hq he
    (A.compact_range ν hY ev hev hi hv f hf) ?_ (Hom.lie q) hw
  intro v hk
  change ev v = 0 at hk
  change ev (γ (A.j a) v) = 0
  rw [hev,hk,map_zero]

end Langlands.HarishChandra.Parabolic.Splitting

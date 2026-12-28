import LanglandsLean.RepresentationTheory.HarishChandra.Induction.EvaluationEigenform
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.EvaluationSubmodule
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetCharacter

/-! # Ordinary exponents detected by any nonzero map to induction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

open Jacquet PairInduction
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K p l g E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  (A : Splitting e p) (ν : LieCharacter ℂ l)
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E} [(joint τ d).IsIrreducible]
  {a : l} {ω : ℂ}

set_option quotPrecheck false
local notation "I" => (Parabolic.induction A.r ν τ d P e.i A.j)
local notation "ε" => (compact_evaluation P e.i A.j A.r ν τ d)
local notation "χ" => (ν a + halfTrace A.r (A.t a) + ω)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1200000 in
/-- The transpose of evaluation gives a nonzero eigenform on the source
of any nonzero morphism, including a morphism on a submodule.

Blueprint: harish_chandra.submodule_eigenform
-/
theorem Splitting.submodule_eigenform {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (FreeMonoid (K ⊕ g)) V}
    (hω : ∀ x, d a x = ω • x)
    (T : IntertwiningMap π (I).obj.ρ) (hn : T ≠ 0) :
    eigenforms π ((fun X ↦ FreeMonoid.of (.inr X)) '' A.positiveDirections a)
      (FreeMonoid.of (.inr (e.b a))) χ ≠ ⊥ := by
  have hne : Nontrivial E := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (FreeMonoid (H ⊕ l))) (joint τ d).asModule
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hx
  have := irreducible A.r ν τ d (fun x ↦ ⟨_,A.rt x⟩)
  have hT : T.range _ _ ≠ ⊥ := by
    intro h
    apply hn
    refine DFunLike.ext _ _ fun z ↦ ?_
    have hz : T z ∈ T.range _ _ := ⟨z,rfl⟩
    rw [h] at hz
    exact hz
  obtain ⟨_,⟨v,rfl⟩,he⟩ := evaluate_submodule P (inclusion e.i A.j)
    (joint τ (action A.r ν d)) (T.range _ _) hT x
  change ε (T v) = x at he
  refine (Submodule.ne_bot_iff _).mpr
    ⟨f.comp ((ε).toLinearMap.comp T.toLinearMap),mem_eigenforms.mpr ⟨?_,?_⟩,fun h ↦ ?_⟩
  · rintro _ ⟨_,⟨Y,⟨hy,c,hc,he'⟩,rfl⟩,rfl⟩ u
    change f (ε (T (π (FreeMonoid.of (.inr (A.j Y))) u))) = 0
    rw [T.isIntertwining]
    change f (ε ((I).differential (A.j Y) (T u))) = 0
    have hz := contracting_action A.r ν d (-(A.t a)) Y hy
      (neg_neg_of_pos hc) (by rw [neg_lie,he',Complex.ofReal_neg,neg_smul])
    rw [compact_evaluation_lie,hz,LinearMap.zero_apply,map_zero]
  · intro u
    change f (ε (T (π (FreeMonoid.of (.inr (e.b a))) u))) = χ • f (ε (T u))
    rw [T.isIntertwining]
    change f (ε ((I).differential (e.b a) (T u))) = _
    rw [← A.jt,compact_evaluation_lie]
    change f (d (A.r (A.t a)) (ε (T u)) + (ν (A.r (A.t a)) +
      halfTrace A.r (A.t a)) • ε (T u)) = _
    rw [A.rt,hω,add_smul (ν a + _),add_comm,map_add,map_smul,map_smul]
  · have hz : f (ε (T v)) = 0 := LinearMap.congr_fun h v
    exact hf (he ▸ hz)

end Langlands.HarishChandra.Parabolic

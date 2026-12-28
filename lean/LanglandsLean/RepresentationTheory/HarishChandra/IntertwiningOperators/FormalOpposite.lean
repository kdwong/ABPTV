import LanglandsLean.RepresentationTheory.HarishChandra.Jets.OppositeEvaluation
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.FormalLift

/-! # A formal intertwiner for the full ambient pair -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {B : Splitting e p'}
  {ν : ℂ → LieCharacter ℂ l} {η : Dual ℂ g}

  {E V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  {q : Representation.IntertwiningMap (ρ.comp e.i) τ}
  {σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V}
  (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)
  (hη : IsRegularDirection A B ν η)

set_option quotPrecheck false
local notation "M" => ((σ 1).toLinearMap - (σ 0).toLinearMap)

variable {δ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V} {a : l}

include h hη

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Along a regular line the opposite intertwiner exists as a formal series
with constant coefficient the identity.

Blueprint: harish_chandra.formal_opposite
-/
theorem IsCompactFamily.formal_opposite [HasCentralRadical ℂ g] [HasCentralRadical ℂ l]
    [Nontrivial V] (ho : Opposite A B a)
    (h' : IsCompactFamily P B.j B.r ν (fun _ ↦ d) δ q) :
    ∃ T : ℕ → Representation.IntertwiningMap ρ ρ, T 0 = Representation.IntertwiningMap.id ρ ∧
      IsFormalHom σ δ T := by
  have hn : q.toLinearMap ≠ 0 := by
    intro he
    obtain ⟨v,hv⟩ := exists_ne (0:V)
    exact hv (h.separates v fun k ↦ LinearMap.congr_fun he _)
  obtain ⟨F,h₀,hf⟩ := h.opposite_evaluation hη ho hn
  obtain ⟨U,hu,ht⟩ := h'.formal_lift B.sum h.compatible hf
  refine ⟨U,DFunLike.ext _ _ fun v ↦ ?_,hu⟩
  change U 0 v = v
  apply sub_eq_zero.mp
  refine h.separates _ fun k ↦ ?_
  rw [map_sub,map_sub,← (U 0).isIntertwining,ht,h₀,sub_self]

end Langlands.HarishChandra.Parabolic

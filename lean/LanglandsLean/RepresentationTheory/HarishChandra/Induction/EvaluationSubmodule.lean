import LanglandsLean.RepresentationTheory.HarishChandra.Induction.PairInduction
import Mathlib.RepresentationTheory.Irreducible

/-! # Evaluation on submodules of an algebraic induction -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra.PairInduction

variable {K g B E : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Monoid B]
  [AddCommGroup E] [Module ℂ E]

variable (P : HarishChandraPair K g) (j : B →* FreeMonoid (K ⊕ g)) (τ : Representation ℂ B E)

attribute [local instance] additive

set_option quotPrecheck false
local notation "I" => (space P j τ).toRepresentation

set_option backward.isDefEq.respectTransparency false in
/-- The separating evaluation is onto on each nonzero submodule
when the inducing representation is irreducible.

Blueprint: harish_chandra.evaluation_submodule
-/
theorem evaluate_submodule [τ.IsIrreducible] (U : Subrepresentation I) (hu : U ≠ ⊥)
    (x : E) : ∃ v ∈ U, (evaluation P j τ).toLinearMap v = x := by
  let T := evaluation P j τ
  let a : IntertwiningMap (U.toRepresentation.comp j) τ :=
    ⟨T.toLinearMap.comp U.toSubmodule.subtype,
      fun b ↦ LinearMap.ext fun v ↦ T.isIntertwining _ _ b v.val⟩
  rcases IsIrreducible.surjective_or_eq_zero a with hs | hz
  · obtain ⟨v,hv⟩ := hs x
    exact ⟨v.val, v.property, hv⟩
  exfalso
  apply hu
  refine bot_unique fun v hv ↦ eq_zero_of_evaluation P j τ v (fun d ↦ ?_)
  exact DFunLike.congr_fun hz ⟨_, U.apply_mem_toSubmodule d hv⟩

end Langlands.HarishChandra.PairInduction

import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Category
import Mathlib.RepresentationTheory.Coinduced

/-! # Algebraic induction and Frobenius reciprocity

For a morphism of pairs, induction here means the right adjoint to restriction.
We use simultaneous actions as in HarishChandra.Hom. In ordinary parabolic
induction the action on the inducing space includes the normalizing character.
-/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra.PairInduction

variable {K g B E : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Monoid B]
  [AddCommGroup E] [Module ℂ E]

variable (P : HarishChandraPair K g) (j : B →* FreeMonoid (K ⊕ g)) (τ : Representation ℂ B E)

/-- The largest subrepresentation of the coinduced representation on which all
the relations of the pair hold. For a subpair, B acts by its two sets of generators.

Blueprint: harish_chandra.pair_induction
-/
def space : Subrepresentation (coind j τ) where
  toSubmodule := ⨅ d : FreeMonoid (K ⊕ g), (relationSpace P (coind j τ)).comap (coind j τ d)
  apply_mem_toSubmodule a f hf := by
    refine (Submodule.mem_iInf _).mpr fun d ↦ ?_
    change coind j τ d (coind j τ a f) ∈ relationSpace P (coind j τ)
    rw [← Module.End.mul_apply, ← map_mul]
    exact (Submodule.mem_iInf _).mp hf (d * a)

set_option quotPrecheck false

local notation "I" => (space P j τ).toSubmodule
local notation "indρ" => (space P j τ).toRepresentation

-- Deliberately unmarked. This is the inherited additive group of the submodule.
@[instance_reducible] def additive : AddCommGroup I := Submodule.addCommGroup (R := ℂ) I

attribute [local instance] additive

set_option backward.isDefEq.respectTransparency false in
/-- Coinduction with the relations of the ambient algebraic pair.

Blueprint: harish_chandra.pair_induction
-/
def induced : GK P := by
  refine ⟨Rep.of indρ, (exists_joint_iff P indρ).mpr ?_⟩
  intro f
  obtain ⟨p, hp⟩ := (I).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (I).subtype_injective)
  have h : coind j τ 1 f.val ∈ relationSpace P (coind j τ) :=
    (Submodule.mem_iInf _).mp f.property 1
  rw [map_one, Module.End.one_apply] at h
  exact Relations.map (v := f.val) (R := coind j τ) h p f
    (fun d ↦ LinearMap.congr_fun hp (indρ d f))

/-- The map to the inducing module is evaluation at the identity.

Blueprint: harish_chandra.pair_induction
-/
def evaluation : IntertwiningMap ((indρ).comp j) τ where
  toLinearMap := (LinearMap.proj 1).comp ((coindV j τ).subtype.comp (I).subtype)
  isIntertwining' b := LinearMap.ext fun f ↦ by
    change f.val.val (1 * j b) = τ b (f.val.val 1)
    rw [one_mul, ← f.val.property b 1, mul_one]

/-- Evaluation after translation recovers the value of the function.

Blueprint: harish_chandra.pair_induction
-/
theorem evaluation_translate (d : FreeMonoid (K ⊕ g)) (f : I) :
    evaluation P j τ (indρ d f) = f.val.val d :=
  congrArg f.val.val (one_mul d)

/-- Translates of evaluation separate all vectors of the induced module.

Blueprint: harish_chandra.pair_induction
-/
theorem eq_zero_of_evaluation (f : I)
    (h : ∀ d : FreeMonoid (K ⊕ g), evaluation P j τ (indρ d f) = 0) : f = 0 := by
  exact Subtype.ext (Subtype.ext (funext fun d ↦ (evaluation_translate P j τ d f).symm.trans (h d)))

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (FreeMonoid (K ⊕ g)) V}

/-- The map to the unrestricted coinduced representation. -/
private def orbit (a : IntertwiningMap (π.comp j) τ) : π.IntertwiningMap (coind j τ) where
  toLinearMap := {
    toFun v := ⟨fun d ↦ a (π d v), fun b d ↦ by
      change a (π (j b * d) v) = τ b (a (π d v))
      rw [map_mul, Module.End.mul_apply]
      exact a.isIntertwining _ _ b _⟩
    map_add' v w := Subtype.ext (funext fun d ↦ by
      change a (π d (v + w)) = a (π d v) + a (π d w)
      rw [map_add, map_add])
    map_smul' c v := Subtype.ext (funext fun d ↦ by
      change a (π d (c • v)) = c • a (π d v)
      rw [map_smul, map_smul]) }
  isIntertwining' d := LinearMap.ext fun v ↦ Subtype.ext (funext fun b ↦ by
    change a (π b (π d v)) = a (π (b*d) v)
    rw [map_mul, Module.End.mul_apply])

variable (hπ : ∀ v, Relations P π v)

/-- The unique simultaneous intertwiner whose evaluation is the given map.

Blueprint: harish_chandra.pair_induction
-/
def lift (hπ : ∀ v, Relations P π v) (a : IntertwiningMap (π.comp j) τ) :
    π.IntertwiningMap indρ where
  toLinearMap := (orbit j τ a).toLinearMap.codRestrict I fun v ↦ by
    refine (Submodule.mem_iInf _).mpr fun d ↦ ?_
    change Relations P (coind j τ) (coind j τ d (orbit j τ a v))
    rw [← (orbit j τ a).isIntertwining]
    exact (hπ _).map (orbit j τ a).toLinearMap _ (fun m ↦ (orbit j τ a).isIntertwining _ _ m _)
  isIntertwining' d := LinearMap.ext fun v ↦ Subtype.ext ((orbit j τ a).isIntertwining _ _ d v)

/-- The induced map has the prescribed evaluation.

Blueprint: harish_chandra.pair_induction
-/
theorem evaluation_lift (a : IntertwiningMap (π.comp j) τ) (v : V) :
    evaluation P j τ (lift P j τ hπ a v) = a v := by
  change a (π 1 v) = a v
  rw [map_one, Module.End.one_apply]

/-- Evaluation at the identity is the linear Frobenius reciprocity isomorphism.

Blueprint: harish_chandra.pair_induction
-/
def frobenius (hπ : ∀ v, Relations P π v) :
    π.IntertwiningMap indρ ≃ₗ[ℂ] IntertwiningMap (π.comp j) τ where
  toFun f := ⟨(evaluation P j τ).toLinearMap.comp f.toLinearMap, fun b ↦ LinearMap.ext fun v ↦ by
    change evaluation P j τ (f (π (j b) v)) = τ b (evaluation P j τ (f v))
    rw [f.isIntertwining]
    exact (evaluation P j τ).isIntertwining _ _ b _⟩
  invFun := lift P j τ hπ
  left_inv f := DFunLike.ext _ _ fun v ↦ Subtype.ext (Subtype.ext (funext fun d ↦ by
    change evaluation P j τ (f (π d v)) = (f v).val.val d
    rw [f.isIntertwining, evaluation_translate]))
  right_inv a := DFunLike.ext _ _ (evaluation_lift P j τ hπ a)
  map_add' _ _ := DFunLike.ext _ _ fun _ ↦ map_add (evaluation P j τ) _ _
  map_smul' _ _ := DFunLike.ext _ _ fun _ ↦ map_smul (evaluation P j τ) _ _

end Langlands.HarishChandra.PairInduction

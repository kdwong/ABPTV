import LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedInduction
import Mathlib.Algebra.Exact.Basic

/-! # Induced morphisms and left exactness -/

noncomputable section

open Langlands.RealCoveringGroups Representation LieAlgebra

namespace Langlands.HarishChandra

namespace PairInduction

attribute [local instance] additive

variable {K g B E F W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Monoid B]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] [AddCommGroup W] [Module ℂ W]
  (P : HarishChandraPair K g) (j : B →* FreeMonoid (K ⊕ g))
  {τ : Representation ℂ B E} {ρ : Representation ℂ B F} {σ : Representation ℂ B W}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

/-- The map on induced modules attached to a morphism of the inducing data.

Blueprint: harish_chandra.induced_morphisms
-/
def map : (τ.IntertwiningMap ρ) →ₗ[ℂ]
    (space P j τ).toRepresentation.IntertwiningMap (space P j ρ).toRepresentation where
  toFun := fun f ↦ lift P j ρ
    ((exists_joint_iff P _).mp (induced P j τ).property) (f.comp (evaluation P j τ))
  map_add' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ Subtype.ext (Subtype.ext (funext fun _ ↦ rfl))
  map_smul' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ Subtype.ext (Subtype.ext (funext fun _ ↦ rfl))

/-- An induced morphism applies the given linear map to each value.

Blueprint: harish_chandra.induced_morphisms
-/
theorem map_value (f : τ.IntertwiningMap ρ) (v : (space P j τ).toSubmodule) (d) :
    (map P j f v).val.val d = f (v.val.val d) :=
  congrArg f (evaluation_translate P j τ d v)

/-- Evaluation commutes with maps on the inducing module.

Blueprint: harish_chandra.induced_morphisms
-/
theorem evaluation_map (f : τ.IntertwiningMap ρ) (v : (space P j τ).toSubmodule) :
    evaluation P j ρ (map P j f v) = f (evaluation P j τ v) := map_value P j f v 1

/-- Induction preserves the identity.

Blueprint: harish_chandra.induced_morphisms
-/
theorem map_id : map P j (IntertwiningMap.id τ) =
    IntertwiningMap.id (space P j τ).toRepresentation :=
  DFunLike.ext _ _ fun v ↦ Subtype.ext (Subtype.ext (funext fun d ↦ map_value P j _ v d))

/-- Induction preserves composition.

Blueprint: harish_chandra.induced_morphisms
-/
theorem map_comp (f : τ.IntertwiningMap ρ) (g : ρ.IntertwiningMap σ) :
    map P j (g.comp f) = (map P j g).comp (map P j f) := by
  refine DFunLike.ext _ _ fun v ↦ Subtype.ext (Subtype.ext (funext fun d ↦ ?_))
  change (map P j (g.comp f) v).val.val d = (map P j g (map P j f v)).val.val d
  rw [map_value, map_value, map_value]
  rfl

/-- An inclusion of the inducing data gives an inclusion of inductions.

Blueprint: harish_chandra.induced_morphisms
-/
theorem map_injective (f : τ.IntertwiningMap ρ) (hf : Function.Injective f) :
    Function.Injective (map P j f) := by
  intro v w he
  refine Subtype.ext (Subtype.ext (funext fun d ↦ hf ?_))
  rw [← map_value P j, ← map_value P j, he]

/-- Algebraic induction is left exact.

Blueprint: harish_chandra.induced_morphisms
-/
theorem map_exact (f : τ.IntertwiningMap ρ) (g : ρ.IntertwiningMap σ)
    (hf : Function.Injective f) (he : Function.Exact f g) :
    Function.Exact (map P j f) (map P j g) := by
  let S := (map P j g).ker _ _
  let q : IntertwiningMap (S.toRepresentation.comp j) ρ :=
    ⟨(evaluation P j ρ).toLinearMap.comp S.toSubmodule.subtype, fun b ↦
      LinearMap.ext fun v ↦ (evaluation P j ρ).isIntertwining _ _ b v.val⟩
  have hq (v : S.toSubmodule) : q v ∈ Set.range f := by
    apply (he _).mp
    have hv : map P j g v.val = 0 := v.property
    change g (evaluation P j ρ v.val) = 0
    rw [← evaluation_map P j, hv, map_zero]
  obtain ⟨p, hp⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have ha (v : S.toSubmodule) : f (p (q v)) = q v := by
    obtain ⟨x, hx⟩ := hq v
    rw [← hx]
    exact congrArg f (LinearMap.congr_fun hp x)
  let a : IntertwiningMap (S.toRepresentation.comp j) τ :=
    ⟨p.comp q.toLinearMap, fun b ↦ LinearMap.ext fun v ↦ hf (by
      change f (p (q ((S.toRepresentation.comp j) b v))) = f (τ b (p (q v)))
      rw [ha, f.isIntertwining, ha, q.isIntertwining])⟩
  have hr : ∀ v, Relations P S.toRepresentation v :=
    (exists_joint_iff P _).mp (GK.submodule (X := induced P j ρ) S).property
  let A := lift P j τ hr a
  intro v
  constructor
  · intro hv
    let x : S.toSubmodule := ⟨v, hv⟩
    refine ⟨A x, Subtype.ext (Subtype.ext (funext fun d ↦ ?_))⟩
    rw [map_value]
    change f (p (q (S.toRepresentation d x))) = v.val.val d
    rw [ha]
    exact evaluation_translate P j ρ d v
  · rintro ⟨x, rfl⟩
    refine Subtype.ext (Subtype.ext (funext fun d ↦ ?_))
    change (map P j g (map P j f x)).val.val d = 0
    rw [map_value, map_value]
    exact he.apply_apply_eq_zero _

end PairInduction

namespace Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H p l E F : Type*} [Group H] [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {τ : Representation ℂ H E} {ρ : Representation ℂ H F}
  {d : l →ₗ⁅ℂ⁆ Module.End ℂ E} {e : l →ₗ⁅ℂ⁆ Module.End ℂ F}

/-- Inflation and a common normalizing twist preserve the underlying map.

Blueprint: harish_chandra.induced_morphisms
-/
def twistHom (r : p →ₗ⁅ℂ⁆ l) (ν : LieCharacter ℂ l) (f : Hom τ d ρ e) :
    Hom τ (action r ν d) ρ (action r ν e) := by
  refine mkHom f.toLinearMap (fun k v ↦ (Hom.group f).isIntertwining _ _ k v) ?_
  intro Y v
  change f (d (r Y) v + (ν (r Y) + halfTrace r Y) • v) =
    e (r Y) (f v) + (ν (r Y) + halfTrace r Y) • f v
  rw [map_add, map_smul, Hom.lie]

end Parabolic

end Langlands.HarishChandra

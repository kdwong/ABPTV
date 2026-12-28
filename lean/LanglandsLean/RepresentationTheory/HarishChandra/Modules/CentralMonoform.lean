import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralAction
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Monoform

/-! # Morphisms on submodules under a common scalar twist -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g g₁ V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [LieRing g₁] [LieAlgebra ℂ g₁]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
  {σ : g →ₗ⁅ℂ⁆ End ℂ V} {δ : g →ₗ⁅ℂ⁆ End ℂ W}
  {r : g₁ →ₗ⁅ℂ⁆ g}

variable (hr : Function.Surjective r) (c : LieCharacter ℂ g₁)

private def descendRestricted
    (S : Subrepresentation (joint ρ (centralAction r c σ)))
    (f : IntertwiningMap S.toRepresentation (joint τ (centralAction r c δ))) :
    IntertwiningMap (descendSubmodule hr S).toRepresentation (joint τ δ) := by
  let D := descendSubmodule hr S
  refine ⟨f.toLinearMap,fun w ↦ LinearMap.ext fun x ↦ ?_⟩
  change f (D.toRepresentation w x) = joint τ δ w (f x)
  induction w using FreeMonoid.inductionOn generalizing x with
  | one => simp
  | mul a b ha hb =>
    rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,ha,hb]
  | of a =>
    cases a with
    | inl k => exact f.isIntertwining _ _ (FreeMonoid.of (.inl k)) x
    | inr Y =>
      obtain ⟨X,rfl⟩ := hr Y
      let y : S.toSubmodule := x
      let z : S.toSubmodule := D.toRepresentation (FreeMonoid.of (.inr (r X))) x
      have he : S.toRepresentation (FreeMonoid.of (.inr X)) y =
          z + c X • y := Subtype.ext rfl
      have hf : f (S.toRepresentation (FreeMonoid.of (.inr X)) y) =
          δ (r X) (f y) + c X • f y := f.isIntertwining _ _ (FreeMonoid.of (.inr X)) y
      rw [he,map_add,map_smul,add_left_inj] at hf
      exact hf

include hr

/-- Vanishing from any proper submodule survives the scalar twist.

Blueprint: harish_chandra.central_monoform
-/
theorem central_vanishing
    (h : ∀ S : Subrepresentation (joint ρ σ), S ≠ ⊤ →
      ∀ f : IntertwiningMap S.toRepresentation (joint τ δ), f = 0)
    (S : Subrepresentation (joint ρ (centralAction r c σ))) (hs : S ≠ ⊤)
    (f : IntertwiningMap S.toRepresentation (joint τ (centralAction r c δ))) : f = 0 := by
  have hd : descendSubmodule hr S ≠ ⊤ := by
    intro e
    have he := congrArg Subrepresentation.toSubmodule e
    exact hs (Subrepresentation.toSubmodule_injective he)
  exact DFunLike.ext _ _ fun x ↦ DFunLike.congr_fun (h _ hd (descendRestricted hr c S f)) x

/-- Monoformness survives the scalar twist.

Blueprint: harish_chandra.central_monoform
-/
theorem central_monoform (h : IsMonoform (joint ρ σ)) :
    IsMonoform (joint ρ (centralAction r c σ)) := by
  refine ⟨h.1,fun S f hn ↦ h.2 _ (descendRestricted hr c S f) ?_⟩
  exact fun he ↦ hn (DFunLike.ext _ _ fun x ↦ DFunLike.congr_fun he x)

end Langlands.HarishChandra

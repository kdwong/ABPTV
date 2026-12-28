import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RegularFunctions

/-! # Right translation on regular functions -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.regularFunctions

variable {K H : Type*} [Group K] [Group H]
  (G : ComplexAffineGroup K) (E : Type*) [AddCommGroup E] [Module ℂ E]

/-- The group acts on regular vector-valued functions by right translation.

Blueprint: harish_chandra.regular_action
-/
def rightAction : Representation ℂ K (regularFunctions G E) where
  toFun := fun a ↦
    { toFun := fun f ↦ ⟨fun k ↦ f.val (k*a), regularFunctions.right f.property a⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := LinearMap.ext fun f ↦ Subtype.ext (funext fun k ↦ congrArg f.val (mul_one k))
  map_mul' := fun x y ↦ LinearMap.ext fun f ↦
    Subtype.ext (funext fun k ↦ congrArg f.val (mul_assoc k x y).symm)

/-- Right translation on the full space is rational.

Blueprint: harish_chandra.regular_action
-/
theorem rational_rightAction : G.IsRational (rightAction G E) :=
  rational (regularFunctions G E).subtype (regularFunctions G E).subtype_injective
    (fun f ↦ translate f.property)

variable {G} {E} {D : ComplexAffineGroup H} {π : Representation ℂ K E}

/-- Rationality is preserved by an algebraic group homomorphism.

Blueprint: harish_chandra.regular_action
-/
theorem rational_restriction (i : H →* K) (hi : ∀ f, G.Regular f → D.Regular (f ∘ i))
    (h : G.IsRational π) : D.IsRational (π.comp i) := by
  refine ⟨?_, fun v l ↦ hi _ (h.2 v l)⟩
  intro v
  obtain ⟨S, hv, hs⟩ := h.1 v
  exact ⟨⟨S.toSubmodule, fun x ↦ S.apply_mem_toSubmodule (i x)⟩, hv, hs⟩

end Langlands.HarishChandra.regularFunctions

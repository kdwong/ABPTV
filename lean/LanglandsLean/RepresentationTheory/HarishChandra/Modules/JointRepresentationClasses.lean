import Mathlib.RingTheory.SimpleModule.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.JointActionGenerators
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! # Isomorphism classes for a compact group and a Lie algebra action -/

noncomputable section

namespace Langlands.RealCoveringGroups

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A complex module with the prescribed compact group and Lie algebra actions.

Blueprint: harish_chandra.joint_actions, unitary_shimura.distinguished_factor
-/
structure JointRepresentation (K g : Type*) [Group K] [LieRing g] [LieAlgebra ℂ g] where
  V : ModuleCat.{u} ℂ
  compactAction : Representation ℂ K V
  lieAction : g →ₗ⁅ℂ⁆ Module.End ℂ V

namespace JointRepresentation

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]

/-- An isomorphism intertwines both actions on the given modules.

Blueprint: harish_chandra.joint_actions, unitary_shimura.distinguished_factor
-/
def IsIsomorphic (X Y : JointRepresentation.{u} K g) : Prop :=
  ∃ e : X.V ≃ₗ[ℂ] Y.V, (∀ t v, e (X.compactAction t v) = Y.compactAction t (e v)) ∧
    ∀ Z v, e (X.lieAction Z v) = Y.lieAction Z (e v)

/-- Isomorphism is an equivalence relation on joint representations.

Blueprint: harish_chandra.joint_actions, unitary_shimura.distinguished_factor
-/
def isomorphismSetoid : Setoid (JointRepresentation.{u} K g) where
  r := IsIsomorphic
  iseqv := {
    refl := fun X ↦ ⟨LinearEquiv.refl ℂ X.V, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    symm := by
      rintro X Y ⟨e, hK, hL⟩
      refine ⟨e.symm, fun t v ↦ ?_, fun Z v ↦ ?_⟩
      · apply e.injective
        rw [e.apply_symm_apply, hK, e.apply_symm_apply]
      · apply e.injective
        rw [e.apply_symm_apply, hL, e.apply_symm_apply]
    trans := by
      rintro X Y Z ⟨e, heK, heL⟩ ⟨f, hfK, hfL⟩
      refine ⟨e.trans f, fun t v ↦ ?_, fun A v ↦ ?_⟩
      · change f (e (X.compactAction t v)) = Z.compactAction t (f (e v))
        rw [heK, hfK]
      · change f (e (X.lieAction A v)) = Z.lieAction A (f (e v))
        rw [heL, hfL] }

/-- The isomorphism classes of joint representations satisfying a specified property.

Blueprint: harish_chandra.joint_actions, unitary_shimura.distinguished_factor
-/
abbrev IsomorphismClasses (P : JointRepresentation.{u} K g → Prop) :=
  Quotient (isomorphismSetoid.comap (Subtype.val : {X // P X} → JointRepresentation.{u} K g))

/-- Occurrence of a compact type is preserved by a joint isomorphism.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem IsIsomorphic.exists_nonzero_intertwiner
    {X Y : JointRepresentation.{u} K g} (h : X.IsIsomorphic Y)
    {W : Type*} [AddCommGroup W] [Module ℂ W] (μ : Representation ℂ K W)
    (f : μ.IntertwiningMap X.compactAction) (hf : f ≠ 0) :
    ∃ j : μ.IntertwiningMap Y.compactAction, j ≠ 0 := by
  obtain ⟨e, he, _⟩ := h
  let j : μ.IntertwiningMap Y.compactAction :=
    ⟨e.toLinearMap.comp f.toLinearMap, fun t ↦ LinearMap.ext fun v ↦ by
      change e (f (μ t v)) = Y.compactAction t (e (f v))
      rw [f.isIntertwining, he]⟩
  refine ⟨j, fun hzero ↦ hf ?_⟩
  ext v
  change f v = 0
  apply e.injective
  change j v = e 0
  rw [hzero, map_zero]
  rfl

end JointRepresentation

end Langlands.RealCoveringGroups
